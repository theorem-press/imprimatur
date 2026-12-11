/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Record

/-!
# The extractor's views print what they say

Over the pure host (`Imprimatur.Replay`), a view is run from some state;
the model's development and notation (`Model.Record`) are functions of the
record alone. This module shows the two agree. `Returns x b` says that
whenever `x` answers, from any state, it answers `b`; it is closed under
`pure`, `bind`, `map` and the layouts' monadic maps, and an isolated
computation returns what it returns from the record's own world
(`returns_isolated`). Hence a part's printing returns `Model.print`, and
what `mathViewWith`, `gatherProse` and `gatherRules` return is the layout
of the parts the model's development says, each printed by the model's
notation (docs/verified-extraction.md, phase F, step 4).
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-! ## The laws of running -/

/-- Running a bind: the first computation, then the second from the state
it left, unless it failed. -/
theorem run_bind {α β : Type} (env : Env) (s : State) (x : ReplayM α) (k : α → ReplayM β) :
    Replay.run env s (x >>= k) =
      match Replay.run env s x with
      | (.ok a, s') => Replay.run env s' (k a)
      | (.error e, s') => (.error e, s') := by
  rcases h : Replay.run env s x with ⟨r, s'⟩
  simp only [Replay.run] at h ⊢
  cases r <;> simp [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind, h] <;> rfl

/-- Running a map. -/
theorem run_map {α β : Type} (env : Env) (s : State) (f : α → β) (x : ReplayM α) :
    Replay.run env s (f <$> x) =
      match Replay.run env s x with
      | (.ok a, s') => (.ok (f a), s')
      | (.error e, s') => (.error e, s') := by
  rcases h : Replay.run env s x with ⟨r, s'⟩
  simp only [Replay.run] at h ⊢
  cases r <;> simp [ReaderT.run_map, ExceptT.run_map, StateT.run_map, h] <;> rfl

/-- Running `pure`. -/
theorem run_pure {α : Type} (env : Env) (s : State) (a : α) :
    Replay.run env s (pure a : ReplayM α) = (.ok a, s) := rfl

/-- Running an isolated computation: the computation from the record's own
world with nothing logged, its answer, the world as it was, and its logs
appended. This is `isolated`'s definition. -/
theorem run_isolated {α : Type} (env : Env) (s : State) (x : ReplayM α) :
    Replay.run env s (Replay.isolated x) =
      ((Replay.run env (initial env) x).1,
       { world := s.world, logs := s.logs.append (Replay.run env (initial env) x).2.logs }) := rfl

/-! ## What a computation returns -/

/-- `x` returns `b`: whenever it answers, from any state, the answer is `b`. -/
def Returns {α : Type} (env : Env) (x : ReplayM α) (b : α) : Prop :=
  ∀ s b' s', Replay.run env s x = (.ok b', s') → b' = b

theorem returns_pure {α : Type} (env : Env) (a : α) : Returns env (pure a) a := by
  intro s b' s' h
  rw [run_pure] at h
  cases h; rfl

theorem returns_bind {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} {b : α} {c : β}
    (hx : Returns env x b) (hk : Returns env (k b) c) : Returns env (x >>= k) c := by
  intro s c' s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a =>
    rw [hx s a s₁ hr] at h
    exact hk s₁ c' s' h
  | error e => cases h

theorem returns_map {α β : Type} (env : Env) {x : ReplayM α} {b : α} (f : α → β)
    (hx : Returns env x b) : Returns env (f <$> x) (f b) := by
  intro s c' s' h
  rw [run_map] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a =>
    cases h
    rw [hx _ _ _ hr]
  | error e => cases h

/-- A conditional returns `b` when both branches do. -/
theorem returns_ite {α : Type} (env : Env) (p : Prop) [Decidable p] {x y : ReplayM α} {b : α}
    (hx : Returns env x b) (hy : Returns env y b) : Returns env (if p then x else y) b := by
  split <;> assumption

/-- A conditional of the renderer, run in a context, returns `b` when both
branches do. -/
theorem returns_run_ite {α : Type} (env : Env) (c : Ctx ReplayM) (p : Prop) [Decidable p]
    {x y : RenderIn ReplayM α} {b : α} (hx : Returns env (x.run c) b) (hy : Returns env (y.run c) b) :
    Returns env ((if p then x else y).run c) b := by
  split <;> assumption

/-- A computation of `Unit` returns `()`. -/
theorem returns_unit (env : Env) (x : ReplayM Unit) : Returns env x () := by
  intro _ b' _ _
  cases b'; rfl

/-- An isolated computation returns what it answers from the record's own
world, whatever `d` stands for a failure. -/
theorem returns_isolated {α : Type} (env : Env) (x : ReplayM α) (d : α) :
    Returns env (Replay.isolated x) ((Replay.run env (initial env) x).1.toOption.getD d) := by
  intro s b' s' h
  rw [run_isolated] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rw [h1]
  rfl

/-- The renderer's `isolated` is the host's, with the context passed along. -/
theorem run_renderIn_isolated {α : Type} (c : Ctx ReplayM) (x : RenderIn ReplayM α) :
    (Host.isolated x).run c = Replay.isolated (x.run c) := rfl

/-- Reading the context. -/
theorem run_read (c : Ctx ReplayM) : (read : RenderIn ReplayM (Ctx ReplayM)).run c = pure c := rfl

/-- `Except.toOption` is `some` only of `ok`. -/
theorem Except.toOption_eq_some {ε α : Type} {e : Except ε α} {a : α} (h : e.toOption = some a) : e = .ok a := by
  cases e with
  | error _ => simp [Except.toOption] at h
  | ok b => simp [Except.toOption] at h; rw [h]

/-- Running under a changed context. -/
theorem run_withReader {α : Type} (f : Ctx ReplayM → Ctx ReplayM) (x : RenderIn ReplayM α) (c : Ctx ReplayM) :
    (withReader f x).run c = x.run (f c) := rfl

/-! ## The layouts' monadic maps

The views map over their parts in the renderer's monad (`RenderIn ReplayM`,
a reader of the context); each lemma is about such a map run in a context. -/

theorem returns_mapM' {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, Returns env ((f a).run c) (g a)) → Returns env ((l.mapM' f).run c) (l.map g)
  | [], _ => returns_pure env []
  | a :: l, h => by
    simp only [List.mapM', List.map, ReaderT.run_bind, ReaderT.run_pure]
    exact returns_bind env (h a (List.mem_cons_self ..))
      (returns_bind env (returns_mapM' env c f g l fun a ha => h a (List.mem_cons_of_mem _ ha)) (returns_pure env _))

theorem returns_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (l : List α) (h : ∀ a ∈ l, Returns env ((f a).run c) (g a)) : Returns env ((l.mapM f).run c) (l.map g) := by
  rw [← List.mapM'_eq_mapM]
  exact returns_mapM' env c f g l h

theorem returns_optionMapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (o : Option α) (h : ∀ a ∈ o, Returns env ((f a).run c) (g a)) : Returns env ((o.mapM f).run c) (o.map g) := by
  cases o with
  | none => exact returns_pure env none
  | some a =>
    exact returns_bind env (h a rfl) (returns_pure env _)

theorem returns_Math_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (u : Layout.Math α) (h : ∀ a ∈ u.parts, Returns env ((f a).run c) (g a)) :
    Returns env ((u.mapM f).run c) (u.map g) := by
  cases u with
  | implication hs x =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, ReaderT.run_pure] at h ⊢
    exact returns_bind env (returns_mapM env c f g hs fun a ha => h a (by simp [ha]))
      (returns_bind env (h x (by simp)) (returns_pure env _))
  | definition n as b =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, ReaderT.run_pure] at h ⊢
    exact returns_bind env (returns_mapM env c f g as fun a ha => h a (by simp [ha]))
      (returns_bind env (h b (by simp)) (returns_pure env _))
  | typed n t =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_map] at h ⊢
    exact returns_map env _ (h t (by simp))
  | formula x =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_map] at h ⊢
    exact returns_map env _ (h x (by simp))
  | rule ps x =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, ReaderT.run_pure] at h ⊢
    exact returns_bind env (returns_mapM env c f g ps fun a ha => h a (by simp [ha]))
      (returns_bind env (h x (by simp)) (returns_pure env _))
  | equations rows =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, ReaderT.run_pure] at h ⊢
    refine returns_bind env (returns_mapM env c _ (fun (l, r) => (g l, r.map g)) rows fun (l, r) hlr => ?_)
      (returns_pure env _)
    simp only [ReaderT.run_bind, ReaderT.run_pure]
    exact returns_bind env (h l (by simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by simp⟩))
      (returns_bind env (returns_optionMapM env c f g r fun a ha => h a (by
        simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by cases r <;> simp_all⟩)) (returns_pure env _))

theorem returns_VarKind_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) (u : Layout.VarKind α) :
    Returns env ((u.mapM f).run c) (u.map g) := by
  cases u with
  | ofType ty =>
    simp only [Layout.VarKind.mapM, Layout.VarKind.map, ReaderT.run_map]
    exact returns_map env _ (hf ty)
  | type => exact returns_pure env _
  | prop => exact returns_pure env _

theorem returns_VarGroup_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) (u : Layout.VarGroup α) :
    Returns env ((u.mapM f).run c) (u.map g) := by
  simp only [Layout.VarGroup.mapM, Layout.VarGroup.map, ReaderT.run_bind, ReaderT.run_pure]
  exact returns_bind env (returns_mapM env c f g u.names fun a _ => hf a)
    (returns_bind env (returns_VarKind_mapM env c f g hf u.kind) (returns_pure env _))

theorem returns_Hyp_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) (u : Layout.Hyp α) :
    Returns env ((u.mapM f).run c) (u.map g) := by
  simp only [Layout.Hyp.mapM, Layout.Hyp.map, ReaderT.run_bind, ReaderT.run_pure]
  exact returns_bind env (hf u.formula) (returns_pure env _)

theorem returns_Concl_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) : ∀ (u : Layout.Concl α), Returns env ((u.mapM f).run c) (u.map g)
  | .formula x => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_map]
    exact returns_map env _ (hf x)
  | .conjuncts xs l => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_bind, ReaderT.run_pure]
    exact returns_bind env (returns_mapM env c f g xs fun a _ => hf a) (returns_pure env _)
  | .iff lhs rhs => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_bind, ReaderT.run_pure]
    exact returns_bind env (hf lhs) (returns_bind env (hf rhs) (returns_pure env _))
  | .exists_ w body => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_bind, ReaderT.run_pure]
    exact returns_bind env (hf w) (returns_bind env (returns_Concl_mapM env c f g hf body) (returns_pure env _))

theorem returns_Statement_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) (u : Layout.Statement α) :
    Returns env ((u.mapM f).run c) (u.map g) := by
  simp only [Layout.Statement.mapM, Layout.Statement.map, ReaderT.run_bind, ReaderT.run_pure]
  exact returns_bind env (returns_mapM env c _ _ u.vars fun a _ => returns_VarGroup_mapM env c f g hf a)
    (returns_bind env (returns_mapM env c _ _ u.hyps fun a _ => returns_Hyp_mapM env c f g hf a)
      (returns_bind env (returns_Concl_mapM env c f g hf u.concl) (returns_pure env _)))

theorem returns_Prose_mapM {α β γ δ : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : γ → RenderIn ReplayM δ)
    (f' : α → β) (g' : γ → δ) (hf : ∀ a, Returns env ((f a).run c) (f' a)) (hg : ∀ x, Returns env ((g x).run c) (g' x)) :
    ∀ (u : Layout.Prose α γ), Returns env ((u.mapM f g).run c) (u.map f' g')
  | .define x => by
    simp only [Layout.Prose.mapM, Layout.Prose.map, ReaderT.run_map]
    exact returns_map env _ (hg x)
  | .statement st => by
    simp only [Layout.Prose.mapM, Layout.Prose.map, ReaderT.run_map]
    exact returns_map env _ (returns_Statement_mapM env c f f' hf st)

theorem returns_Rule_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) (ru : Layout.Rule α) :
    Returns env ((ru.mapM f).run c) (ru.map g) := by
  simp only [Layout.Rule.mapM, Layout.Rule.map, ReaderT.run_bind, ReaderT.run_pure]
  exact returns_bind env (returns_mapM env c f g ru.premises fun a _ => hf a)
    (returns_bind env (hf ru.concl) (returns_pure env _))

theorem returns_Item_mapM {α β : Type} (env : Env) (c : Ctx ReplayM) (f : α → RenderIn ReplayM β) (g : α → β)
    (hf : ∀ a, Returns env ((f a).run c) (g a)) : ∀ (it : Layout.Item α), Returns env ((it.mapM f).run c) (it.map g)
  | .rule ru => by
    simp only [Layout.Item.mapM, Layout.Item.map, ReaderT.run_map]
    exact returns_map env _ (returns_Rule_mapM env c f g hf ru)
  | .missing n => returns_pure env _

/-! ## A part printed -/

/-- A part's printing returns the model's print of it. -/
theorem returns_printPart (R : Record) (p : Part) :
    Returns R.env ((printPart p).run R.ctx) (print R p) := by
  unfold print eval printPart printRead
  simp only [ReaderT.run_map, run_renderIn_isolated]
  have h := returns_map R.env (fun x : Layout.Doc × Option Read => x.1)
    (returns_isolated R.env ((withPart p renderTop).run R.ctx) (default, none))
  rw [run_map, run_isolated]
  cases hr : (Replay.run R.env (initial R.env) ((withPart p renderTop).run R.ctx)).1 with
  | ok a => simpa [hr, Except.toOption] using h
  | error e => simpa [hr, Except.toOption] using h

/-- A part printed on one line returns the model's text of it. -/
theorem returns_printText (R : Record) (V : SpliceModel.Validator Part) (p : Part) :
    Returns R.env ((printText p).run R.ctx) ((Notation.ofRecord R V).text p) := by
  unfold printText
  simp only [ReaderT.run_bind]
  exact returns_bind R.env (returns_printPart R p) (returns_pure R.env _)

/-! ## The math view -/

/-- What the `math` view says returns the model's `math`, whatever `d` stands
for a failure. -/
theorem returns_mathPartsWith (R : Record) (c : ConstantInfo) (opts : Array (String × String)) (d : Layout.Math Part) :
    Returns R.env ((mathPartsWith c opts).run R.ctx) ((eval R (mathPartsWith c opts)).toOption.getD d) := by
  unfold eval mathPartsWith
  rw [run_renderIn_isolated, run_isolated]
  exact returns_isolated R.env _ d

/-- A context that strips nothing is itself with nothing stripped. -/
theorem Ctx.strip_eta (c : Ctx ReplayM) (h : c.strip = #[]) : { c with strip := #[] } = c := by
  cases c
  simp only at h
  subst h
  rfl

/-- The `math` view's change of context for `names=full` is the identity on
the view's context, which strips nothing already. -/
theorem viewCtx_full (R : Record) (v : View) :
    (if (parseViewSpec v).opts.any (· == ("names", "full")) = true then { (R.view v).ctx with strip := #[] }
      else (R.view v).ctx) = (R.view v).ctx := by
  by_cases h : (parseViewSpec v).opts.any (· == ("names", "full")) = true
  · simp only [h, ↓reduceIte]
    exact Ctx.strip_eta _ (by simp [Record.view, viewCtx, h])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- **The math view prints what it says.** Whatever the `math` view returns,
run in the view's context, is the math layout of the parts the model's
development says, each printed by the model's notation at the view, at the
view's width. -/
theorem mathViewWith_returns (R : Record) (E : Meta) (V : View → SpliceModel.Validator Part)
    (c : ConstantInfo) (width : Nat) (v : View) :
    Returns R.env ((mathViewWith c width (parseViewSpec v).opts).run (R.view v).ctx)
      (Layout.mathLayout ((((Development.ofEnv E R width).math v (.decl c)).getD default).map (Notation.ofRules R V v).print)
        width) := by
  unfold mathViewWith
  simp only [Development.ofEnv, Notation.ofRules, Notation.ofRecord, mathOf]
  have body : Returns R.env
      ((do return Layout.mathLayout (← (← mathPartsWith c (parseViewSpec v).opts).mapM printPart) width :
          RenderIn ReplayM String).run (R.view v).ctx)
      (Layout.mathLayout (((eval (R.view v) (mathPartsWith c (parseViewSpec v).opts)).toOption.getD default).map
        (print (R.view v))) width) := by
    show Returns R.env ((mathPartsWith c (parseViewSpec v).opts).run (R.view v).ctx >>= fun u =>
      (u.mapM printPart).run (R.view v).ctx >>= fun d => pure (Layout.mathLayout d width)) _
    refine returns_bind R.env (returns_mathPartsWith (R.view v) c _ default) ?_
    exact returns_bind R.env (returns_Math_mapM R.env (R.view v).ctx _ _ _ fun p _ => returns_printPart (R.view v) p)
      (returns_pure R.env _)
  split
  · simp only [ReaderT.run_bind, run_withReader, viewCtx_full]
    exact returns_bind R.env (returns_unit R.env _) body
  · simp only [run_withReader, viewCtx_full]
    exact body


/-- **The math view is adequate.** When the extractor's `math` view of a
declaration answers `t`, from any state, in the view's context, the model's
development rendered in the model's notation has `t` as that view. -/
theorem math_adequate (R : Record) (E : Meta) (V : View → SpliceModel.Validator Part) {c : ConstantInfo}
    {width : Nat} {v : View} (hv : (parseViewSpec v).base = "math")
    {u : Layout.Math Part} (hu : (Development.ofEnv E R width).math v (.decl c) = some u)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s ((mathViewWith c width (parseViewSpec v).opts).run (R.view v).ctx) = (.ok t, s')) :
    (Development.ofEnv E R width).render (Notation.ofRules R V) v (.decl c) = some [.gen t] := by
  rw [mathViewWith_returns R E V c width v s t s' ht]
  have h := SpliceModel.Development.render_math (Development.ofEnv E R width) (Notation.ofRules R V) hv (.decl c)
  rw [hu] at h ⊢
  exact h

/-! ## The prose view -/

/-- What the `prose` view says returns the model's `gather`, whatever `d`
stands for a failure. -/
theorem returns_proseParts (R : Record) (c : ConstantInfo) (listed unfold : Bool) (d : Layout.Prose Part (Layout.Math Part)) :
    Returns R.env ((proseParts c listed unfold).run R.ctx) ((eval R (proseParts c listed unfold)).toOption.getD d) := by
  unfold eval proseParts
  rw [run_renderIn_isolated, run_isolated]
  exact returns_isolated R.env _ d

/-- What the `prose` view says, printed, returns the notation's prose of it. -/
theorem gatherProse_returns (R : Record) (V : SpliceModel.Validator Part) (c : ConstantInfo) (listed unfold : Bool) :
    Returns R.env ((gatherProse c listed unfold).run R.ctx)
      ((Notation.ofRecord R V).prose ((eval R (proseParts c listed unfold)).toOption.getD default)) := by
  unfold gatherProse
  simp only [ReaderT.run_bind]
  refine returns_bind R.env (returns_proseParts R c listed unfold default) ?_
  exact returns_Prose_mapM R.env R.ctx _ _ _ _ (returns_printText R V) (fun d => by
    simp only [ReaderT.run_bind, ReaderT.run_pure]
    exact returns_bind R.env (returns_Math_mapM R.env R.ctx _ _ d fun p _ => returns_printPart R p)
      (returns_pure R.env _)) _

/-- **The prose view prints what it says.** Whatever the `prose` view
returns is the prose layout of the parts the model's development says,
each printed by the model's notation. -/
theorem proseView_returns (R : Record) (V : SpliceModel.Validator Part) (c : ConstantInfo) (width : Nat)
    (opts : Array (String × String)) :
    Returns R.env ((proseView c width opts).run R.ctx)
      (Layout.proseLayout ((Notation.ofRecord R V).prose
        ((eval R (proseParts c (opts.any (· == ("items", "list"))) (opts.any (·.1 == "unfold")))).toOption.getD
          default))) := by
  unfold proseView
  simp only [ReaderT.run_bind, run_read, pure_bind]
  refine returns_bind R.env (gatherProse_returns R V c _ _) ?_
  cases hp : R.ctx.problems with
  | none => exact returns_pure R.env _
  | some problems =>
    exact returns_run_ite R.env R.ctx _ (returns_pure R.env _)
      (returns_bind R.env (returns_unit R.env _) (returns_pure R.env _))

/-- **The prose view is adequate.** When the extractor's `prose` view of a
declaration, under a prose view's options, answers `t`, from any state, in
the view's context, the model's development rendered in the model's
notation has `t` as that view. -/
theorem prose_adequate (R : Record) (E : Meta) (V : View → SpliceModel.Validator Part) {c : ConstantInfo}
    {width : Nat} {v : View} (hv : (parseViewSpec v).base = "prose")
    {u : Layout.Prose Part (Layout.Math Part)} (hu : (Development.ofEnv E R width).gather v (.decl c) = some u)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s ((proseView c width (parseViewSpec v).opts).run (R.view v).ctx) = (.ok t, s')) :
    (Development.ofEnv E R width).render (Notation.ofRules R V) v (.decl c) = some [.gen t] := by
  rw [proseView_returns (R.view v) (V v) c width _ s t s' ht]
  have h := SpliceModel.Development.render_prose (Development.ofEnv E R width) (Notation.ofRules R V) hv (.decl c)
  have hu' : (eval (R.view v) (proseOf v c)).toOption = some u := hu
  rw [hu] at h
  unfold proseOf at hu'
  rw [hu']
  exact h

/-! ## The rules view -/

/-- What a `rules` figure shows returns its parts, whatever `d` stands for a
failure. -/
theorem returns_rulesParts (R : Record) (cs : Array Name) (d : List (Layout.Item Part)) :
    Returns R.env ((rulesParts cs).run R.ctx) ((eval R (rulesParts cs)).toOption.getD d) := by
  unfold eval rulesParts
  rw [run_renderIn_isolated, run_isolated]
  exact returns_isolated R.env _ d

/-- What a `rules` figure shows, printed, returns its items with each
formula the notation's text. -/
theorem gatherRules_returns (R : Record) (V : SpliceModel.Validator Part) (cs : Array Name) :
    Returns R.env ((gatherRules cs).run R.ctx)
      (((eval R (rulesParts cs)).toOption.getD default).map (Layout.Item.map (Notation.ofRecord R V).text)) := by
  unfold gatherRules
  simp only [ReaderT.run_bind]
  refine returns_bind R.env (returns_rulesParts R cs default) ?_
  exact returns_mapM R.env R.ctx _ _ _ fun it _ => returns_Item_mapM R.env R.ctx _ _ (returns_printText R V) it

/-- A figure whose items are all rules, mapped, is those rules mapped. -/
theorem rulesOf_map {β : Type} (t : Part → β) :
    ∀ (items : List (Layout.Item Part)) (qs : List (Layout.Rule Part)), rulesOf items = some qs →
      items.map (Layout.Item.map t) = Layout.ruleItems (qs.map (Layout.Rule.map t))
  | [], qs, h => by
    cases h
    rfl
  | .rule ru :: items, qs, h => by
    simp only [rulesOf, Option.map_eq_some_iff] at h
    obtain ⟨qs', h1, rfl⟩ := h
    simp only [List.map, Layout.Item.map, Layout.ruleItems, rulesOf_map t items qs' h1]
  | .missing _ :: _, _, h => by cases h

/-- **The rules view prints what it says.** Whatever the `rules` view of
constructors returns, when every name is a constructor, is the figure
layout of the rules the model's development says, each formula the model's
notation's text. -/
theorem rulesView_returns (R : Record) (V : SpliceModel.Validator Part) (cs : Array Name)
    {items : List (Layout.Item Part)} (h0 : eval R (rulesParts cs) = .ok items)
    {qs : List (Layout.Rule Part)} (h1 : rulesOf items = some qs) :
    Returns R.env ((rulesView cs).run R.ctx)
      (Layout.figureLayout (Layout.ruleItems (qs.map (Layout.Rule.map (Notation.ofRecord R V).text)))) := by
  unfold rulesView
  simp only [ReaderT.run_bind, run_read, pure_bind]
  rw [← rulesOf_map _ items qs h1]
  have h2 : (eval R (rulesParts cs)).toOption.getD default = items := by rw [h0]; rfl
  rw [← h2]
  refine returns_bind R.env (gatherRules_returns R V _) ?_
  cases hp : R.ctx.problems with
  | none => exact returns_pure R.env _
  | some problems => exact returns_bind R.env (returns_unit R.env _) (returns_pure R.env _)

/-- **The rules view is adequate.** When the extractor's `rules` view of
the constructors a rules view of a statement (a declaration, or a group of
rules) selects answers `t`, from any state, in the view's context, and
every name is a constructor, the model's development rendered in the
model's notation has `t` as that view. -/
theorem rules_adequate (R : Record) (E : Meta) (V : View → SpliceModel.Validator Part) {width : Nat}
    {S : Stmt} {v : View} (hv : (parseViewSpec v).base = "rules") {cs : Array Name}
    (hcs : rulesCtors v S = some cs)
    {qs : List (Layout.Rule Part)} (hq : (Development.ofEnv E R width).ctors v S = some qs)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s ((rulesView cs).run (R.view v).ctx) = (.ok t, s')) :
    (Development.ofEnv E R width).render (Notation.ofRules R V) v S = some [.gen t] := by
  have hq' : (rulesCtors v S).bind (fun cs => (eval (R.view v) (rulesParts cs)).toOption.bind rulesOf) = some qs := hq
  rw [hcs] at hq'
  have hq'' : (eval (R.view v) (rulesParts cs)).toOption.bind rulesOf = some qs := hq'
  obtain ⟨items, h0, h1⟩ := Option.bind_eq_some_iff.mp hq''
  rw [rulesView_returns (R.view v) (V v) _ (Except.toOption_eq_some h0) h1 s t s' ht]
  have h := SpliceModel.Development.render_rules (Development.ofEnv E R width) (Notation.ofRules R V) hv S
  rw [hq] at h
  exact h

end Imprimatur.Model
