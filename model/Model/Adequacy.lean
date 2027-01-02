/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Transcript

/-!
# The extractor's views print what they say, over programs

Over the views' computations as syntax (docs/verified-extraction.md,
phase H): each lemma is of a program run by
the interpreter over the pure host (`Prog.run`), and the interpreter's
homomorphism laws (`Model.Prog`) push it through the views' binds to the
host's methods. The laws over the pure host are in `Model.Host`.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-- The renderer's `isolated`, run, is the host's. -/
theorem run_renderIn_isolated {α : Type} (c : Ctx Prog) (x : RenderIn Prog α) :
    Prog.run ((Host.isolated x).run c) = Replay.isolated (Prog.run (x.run c)) :=
  Prog.run_isolated (x.run c)

/-- Reading the context. -/
theorem run_read (c : Ctx Prog) : (read : RenderIn Prog (Ctx Prog)).run c = pure c := rfl

/-- Running under a changed context. -/
theorem run_withReader {α : Type} (f : Ctx Prog → Ctx Prog) (x : RenderIn Prog α) (c : Ctx Prog) :
    (withReader f x).run c = x.run (f c) := rfl

theorem returns_run_ite {α : Type} (env : Env) (c : Ctx Prog) (p : Prop) [Decidable p] {x y : RenderIn Prog α} {b : α}
    (hx : Returns env (Prog.run (x.run c)) b) (hy : Returns env (Prog.run (y.run c)) b) :
    Returns env (Prog.run ((if p then x else y).run c)) b := by
  by_cases h : p <;> simp [h, hx, hy]

/-! ## The layouts' monadic maps

The views map over their parts in the renderer's monad (`RenderIn Prog`,
a reader of the context); each lemma is about such a map run in a context. -/

theorem returns_mapM' {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β) :
    ∀ (l : List α), (∀ a ∈ l, Returns env (Prog.run ((f a).run c)) (g a)) → Returns env (Prog.run ((l.mapM' f).run c)) (l.map g)
  | [], _ => returns_pure env []
  | a :: l, h => by
    simp only [List.mapM', List.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind env (h a (List.mem_cons_self ..))
      (returns_bind env (returns_mapM' env c f g l fun a ha => h a (List.mem_cons_of_mem _ ha)) (returns_pure env _))

theorem returns_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (l : List α) (h : ∀ a ∈ l, Returns env (Prog.run ((f a).run c)) (g a)) : Returns env (Prog.run ((l.mapM f).run c)) (l.map g) := by
  rw [← List.mapM'_eq_mapM]
  exact returns_mapM' env c f g l h

theorem returns_optionMapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (o : Option α) (h : ∀ a ∈ o, Returns env (Prog.run ((f a).run c)) (g a)) : Returns env (Prog.run ((o.mapM f).run c)) (o.map g) := by
  cases o with
  | none => exact returns_pure env none
  | some a =>
    show Returns env (Prog.run ((f a).run c >>= fun b => pure (some b))) _
    rw [Prog.run_bind]
    exact returns_bind env (h a rfl) (returns_pure env _)

theorem returns_Math_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (u : Layout.Math α) (h : ∀ a ∈ u.parts, Returns env (Prog.run ((f a).run c)) (g a)) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  cases u with
  | implication hs x =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    exact returns_bind env (returns_mapM env c f g hs fun a ha => h a (by simp [ha]))
      (returns_bind env (h x (by simp)) (returns_pure env _))
  | definition n as b =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    exact returns_bind env (returns_mapM env c f g as fun a ha => h a (by simp [ha]))
      (returns_bind env (h b (by simp)) (returns_pure env _))
  | typed n t =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_map, Prog.run_map] at h ⊢
    exact returns_map env _ (h t (by simp))
  | formula x =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_map, Prog.run_map] at h ⊢
    exact returns_map env _ (h x (by simp))
  | rule ps x =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    exact returns_bind env (returns_mapM env c f g ps fun a ha => h a (by simp [ha]))
      (returns_bind env (h x (by simp)) (returns_pure env _))
  | equations rows =>
    simp only [Layout.Math.mapM, Layout.Math.map, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    refine returns_bind env (returns_mapM env c _ (fun (l, r) => (g l, r.map g)) rows fun (l, r) hlr => ?_)
      (returns_pure env _)
    simp only [ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind env (h l (by simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by simp⟩))
      (returns_bind env (returns_optionMapM env c f g r fun a ha => h a (by
        simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by cases r <;> simp_all⟩)) (returns_pure env _))

theorem returns_VarKind_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) (u : Layout.VarKind α) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  cases u with
  | ofType ty =>
    simp only [Layout.VarKind.mapM, Layout.VarKind.map, ReaderT.run_map, Prog.run_map]
    exact returns_map env _ (hf ty)
  | type => exact returns_pure env _
  | prop => exact returns_pure env _

theorem returns_VarGroup_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) (u : Layout.VarGroup α) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  simp only [Layout.VarGroup.mapM, Layout.VarGroup.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  exact returns_bind env (returns_mapM env c f g u.names fun a _ => hf a)
    (returns_bind env (returns_VarKind_mapM env c f g hf u.kind) (returns_pure env _))

theorem returns_Hyp_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) (u : Layout.Hyp α) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  simp only [Layout.Hyp.mapM, Layout.Hyp.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  exact returns_bind env (hf u.formula) (returns_pure env _)

theorem returns_Concl_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) : ∀ (u : Layout.Concl α), Returns env (Prog.run ((u.mapM f).run c)) (u.map g)
  | .formula x => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_map, Prog.run_map]
    exact returns_map env _ (hf x)
  | .conjuncts xs l => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind env (returns_mapM env c f g xs fun a _ => hf a) (returns_pure env _)
  | .iff lhs rhs => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind env (hf lhs) (returns_bind env (hf rhs) (returns_pure env _))
  | .exists_ w body => by
    simp only [Layout.Concl.mapM, Layout.Concl.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind env (hf w) (returns_bind env (returns_Concl_mapM env c f g hf body) (returns_pure env _))

theorem returns_Statement_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) (u : Layout.Statement α) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  simp only [Layout.Statement.mapM, Layout.Statement.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  exact returns_bind env (returns_mapM env c _ _ u.vars fun a _ => returns_VarGroup_mapM env c f g hf a)
    (returns_bind env (returns_mapM env c _ _ u.hyps fun a _ => returns_Hyp_mapM env c f g hf a)
      (returns_bind env (returns_Concl_mapM env c f g hf u.concl) (returns_pure env _)))

theorem returns_Prose_mapM {α β γ δ : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : γ → RenderIn Prog δ)
    (f' : α → β) (g' : γ → δ) (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (f' a)) (hg : ∀ x, Returns env (Prog.run ((g x).run c)) (g' x)) :
    ∀ (u : Layout.Prose α γ), Returns env (Prog.run ((u.mapM f g).run c)) (u.map f' g')
  | .define x => by
    simp only [Layout.Prose.mapM, Layout.Prose.map, ReaderT.run_map, Prog.run_map]
    exact returns_map env _ (hg x)
  | .statement st => by
    simp only [Layout.Prose.mapM, Layout.Prose.map, ReaderT.run_map, Prog.run_map]
    exact returns_map env _ (returns_Statement_mapM env c f f' hf st)

theorem returns_Rule_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) (ru : Layout.Rule α) :
    Returns env (Prog.run ((ru.mapM f).run c)) (ru.map g) := by
  simp only [Layout.Rule.mapM, Layout.Rule.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  exact returns_bind env (returns_mapM env c f g ru.premises fun a _ => hf a)
    (returns_bind env (hf ru.concl) (returns_pure env _))

theorem returns_Item_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (hf : ∀ a, Returns env (Prog.run ((f a).run c)) (g a)) : ∀ (it : Layout.Item α), Returns env (Prog.run ((it.mapM f).run c)) (it.map g)
  | .rule ru => by
    simp only [Layout.Item.mapM, Layout.Item.map, ReaderT.run_map, Prog.run_map]
    exact returns_map env _ (returns_Rule_mapM env c f g hf ru)
  | .missing n => returns_pure env _

/-! ## A part printed -/

/-- A part's printing returns the model's print of it. -/
theorem returns_printPart (R : Transcript) (p : Part) :
    Returns R.env (Prog.run ((printPart p).run R.ctx)) (print R p) := by
  unfold print eval printPart printRead
  simp only [ReaderT.run_map, Prog.run_map, run_renderIn_isolated]
  have h := returns_map R.env (fun x : Layout.Doc × Option Read => x.1)
    (returns_isolated R.env (Prog.run ((withPart p renderTop).run R.ctx)) (default, none))
  rw [Replay.run_map, Model.run_isolated]
  cases hr : (Replay.run R.env (initial R.env) (Prog.run ((withPart p renderTop).run R.ctx))).1 with
  | ok a => simpa [hr, Except.toOption] using h
  | error e => simpa [hr, Except.toOption] using h

/-- A part printed on one line returns the model's text of it. -/
theorem returns_printText (R : Transcript) (V : SpliceModel.Validator Part) (p : Part) :
    Returns R.env (Prog.run ((printText p).run R.ctx)) ((Notation.ofTranscript R V).text p) := by
  unfold printText
  simp only [ReaderT.run_bind, Prog.run_bind]
  exact returns_bind R.env (returns_printPart R p) (returns_pure R.env _)

/-! ## The math view -/

/-- What the `math` view says returns the model's `math`, whatever `d` stands
for a failure. -/
theorem returns_mathPartsWith (R : Transcript) (c : ConstantInfo) (opts : Array (String × String)) (d : Layout.Math Part) :
    Returns R.env (Prog.run ((mathPartsWith c opts).run R.ctx)) ((eval R (mathPartsWith c opts)).toOption.getD d) := by
  unfold eval mathPartsWith
  rw [run_renderIn_isolated, Model.run_isolated]
  exact returns_isolated R.env _ d

/-- A context that strips nothing is itself with nothing stripped. -/
theorem Ctx.strip_eta (c : Ctx Prog) (h : c.strip = #[]) : { c with strip := #[] } = c := by
  cases c
  simp only at h
  subst h
  rfl

/-- The `math` view's change of context for `names=full` is the identity on
the view's context, which strips nothing already. -/
theorem viewCtx_full (R : Transcript) {v : View} (hv : (parseViewSpec v).base = "math") :
    (if (parseViewSpec v).opts.any (· == ("names", "full")) = true then { (R.view v).ctx with strip := #[] }
      else (R.view v).ctx) = (R.view v).ctx := by
  by_cases h : (parseViewSpec v).opts.any (· == ("names", "full")) = true
  · simp only [h, ↓reduceIte]
    exact Ctx.strip_eta _ (by simp [Transcript.view, viewCtx, h, hv])
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- **The math view prints what it says.** Whatever the `math` view returns,
run in the view's context, is the math layout of the parts the model's
development says, each printed by the model's notation at the view, at the
view's width. -/
theorem mathViewWith_returns (R : Transcript) (E : Meta) (V : View → SpliceModel.Validator Part)
    (c : ConstantInfo) (extra : Array (String × String)) (width : Nat) (v : View) (hv : (parseViewSpec v).base = "math") :
    Returns R.env (Prog.run ((mathViewWith c width (specOf v extra).opts).run (R.view v).ctx))
      (Layout.mathLayout ((((Development.ofEnv E R width).math v (.decl c extra)).getD default).map (Notation.ofRules R V v).print)
        width) := by
  unfold mathViewWith
  simp only [specOf_names]
  simp only [Development.ofEnv, Notation.ofRules, Notation.ofTranscript, mathOf]
  have body : Returns R.env
      (Prog.run ((do return Layout.mathLayout (← (← mathPartsWith c (specOf v extra).opts).mapM printPart) width :
          RenderIn Prog String).run (R.view v).ctx))
      (Layout.mathLayout (((eval (R.view v) (mathPartsWith c (specOf v extra).opts)).toOption.getD default).map
        (print (R.view v))) width) := by
    show Returns R.env (Prog.run ((mathPartsWith c (specOf v extra).opts).run (R.view v).ctx >>= fun u =>
      (u.mapM printPart).run (R.view v).ctx >>= fun d => pure (Layout.mathLayout d width))) _
    simp only [Prog.run_bind, Prog.run_pure]
    refine returns_bind R.env (returns_mathPartsWith (R.view v) c _ default) ?_
    exact returns_bind R.env (returns_Math_mapM R.env (R.view v).ctx _ _ _ fun p _ => returns_printPart (R.view v) p)
      (returns_pure R.env _)
  split
  · simp only [ReaderT.run_bind, run_withReader, viewCtx_full R hv]
    rw [Prog.run_bind]
    exact returns_bind R.env (returns_unit R.env _) body
  · simp only [run_withReader, viewCtx_full R hv]
    exact body


/-- **The math view is adequate.** When the extractor's `math` view of a
declaration answers `t`, from any state, in the view's context, the model's
development rendered in the model's notation has `t` as that view. -/
theorem math_adequate (R : Transcript) (E : Meta) (V : View → SpliceModel.Validator Part) {c : ConstantInfo} {extra : Array (String × String)}
    {width : Nat} {v : View} (hv : (parseViewSpec v).base = "math")
    {u : Layout.Math Part} (hu : (Development.ofEnv E R width).math v (.decl c extra) = some u)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((mathViewWith c width (specOf v extra).opts).run (R.view v).ctx)) = (.ok t, s')) :
    (Development.ofEnv E R width).render (Notation.ofRules R V) v (.decl c extra) = some [.gen t] := by
  rw [mathViewWith_returns R E V c extra width v hv s t s' ht]
  have h := SpliceModel.Development.render_math (Development.ofEnv E R width) (Notation.ofRules R V) hv (.decl c extra)
  rw [hu] at h ⊢
  exact h

/-! ## The clauses view -/

theorem returns_Clause_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (u : Layout.Clause α) (h : ∀ a ∈ u.parts, Returns env (Prog.run ((f a).run c)) (g a)) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  simp only [Layout.Clause.mapM, Layout.Clause.map, Layout.Clause.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure,
    Prog.run_pure] at h ⊢
  refine returns_bind env (returns_mapM env c _ (fun (l, r) => (g l, r.map g)) u.rows fun (l, r) hlr => ?_)
    (returns_pure env _)
  simp only [ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  exact returns_bind env (h l (by simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by simp⟩))
    (returns_bind env (returns_optionMapM env c f g r fun a ha => h a (by
      simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by cases r <;> simp_all⟩)) (returns_pure env _))

/-- What the `clauses` view says returns what it says over the transcript,
whatever `d` stands for a failure. -/
theorem returns_clausesParts (R : Transcript) (ds : Array Name) (types : Option (Array String)) (incl excl : Array String)
    (d : List (Layout.Clause Part)) :
    Returns R.env (Prog.run ((clausesParts ds types incl excl).run R.ctx))
      ((eval R (clausesParts ds types incl excl)).toOption.getD d) := by
  unfold eval clausesParts
  rw [run_renderIn_isolated, Model.run_isolated]
  exact returns_isolated R.env _ d

/-- **The clauses view prints what it says.** Whatever the `clauses` view
returns is the clauses layout of the definitions it says over the
transcript, each side of each equation printed by the model's notation. -/
theorem clausesView_returns (R : Transcript) (ds : Array Name) (types : Option (Array String)) (incl excl : Array String) :
    Returns R.env (Prog.run ((clausesView ds types incl excl).run R.ctx))
      (Layout.clausesLayout (((eval R (clausesParts ds types incl excl)).toOption.getD default).map
        (Layout.Clause.map (print R)))) := by
  unfold clausesView
  show Returns R.env (Prog.run ((clausesParts ds types incl excl).run R.ctx >>= fun u =>
    (u.mapM (Layout.Clause.mapM printPart)).run R.ctx >>= fun d => pure (Layout.clausesLayout d))) _
  simp only [Prog.run_bind, Prog.run_pure]
  refine returns_bind R.env (returns_clausesParts R ds types incl excl default) ?_
  exact returns_bind R.env (returns_mapM R.env R.ctx _ _ _ fun c _ =>
    returns_Clause_mapM R.env R.ctx _ _ c fun p _ => returns_printPart R p) (returns_pure R.env _)

/-! ## The grammar view -/

theorem returns_ProdRow_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (row : Layout.ProdRow α) (h : ∀ a ∈ row.parts, Returns env (Prog.run ((f a).run c)) (g a)) :
    Returns env (Prog.run ((row.mapM f).run c)) (row.map g) := by
  cases row with
  | formula pre a post slot =>
    simp only [Layout.ProdRow.mapM, Layout.ProdRow.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind env (h a (by simp [Layout.ProdRow.parts])) (returns_pure env _)
  | text s =>
    simp only [Layout.ProdRow.mapM, Layout.ProdRow.map, ReaderT.run_pure, Prog.run_pure]
    exact returns_pure env _

theorem returns_Production_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (g : α → β)
    (u : Layout.Production α) (h : ∀ a ∈ u.parts, Returns env (Prog.run ((f a).run c)) (g a)) :
    Returns env (Prog.run ((u.mapM f).run c)) (u.map g) := by
  simp only [Layout.Production.mapM, Layout.Production.map, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure,
    Prog.run_pure]
  exact returns_bind env (returns_mapM env c _ (Layout.ProdRow.map g) u.rows fun row hrow =>
    returns_ProdRow_mapM env c f g row fun a ha => h a (by
      simp only [Layout.Production.parts, List.mem_flatMap]; exact ⟨row, hrow, ha⟩)) (returns_pure env _)

/-- What the `grammar|display` view says returns what it says over the
transcript, whatever `d` stands for a failure. -/
theorem returns_displayGrammarParts (R : Transcript) (ds : Array Name) (incl excl : Array String)
    (d : List (Layout.Production Part)) :
    Returns R.env (Prog.run ((displayGrammarParts ds incl excl).run R.ctx))
      ((eval R (displayGrammarParts ds incl excl)).toOption.getD d) := by
  unfold eval displayGrammarParts
  rw [run_renderIn_isolated, Model.run_isolated]
  exact returns_isolated R.env _ d

/-- **The `grammar|display` view prints what it says.** Whatever the view
returns is the layout of the types it says over the transcript, each row's
formula printed by the model's notation. -/
theorem displayGrammarView_returns (R : Transcript) (ds : Array Name) (incl excl : Array String) :
    Returns R.env (Prog.run ((displayGrammarView ds incl excl).run R.ctx))
      (Layout.displayGrammarLayout (((eval R (displayGrammarParts ds incl excl)).toOption.getD default).map
        (Layout.Production.map (print R)))) := by
  unfold displayGrammarView
  show Returns R.env (Prog.run ((displayGrammarParts ds incl excl).run R.ctx >>= fun u =>
    (u.mapM (Layout.Production.mapM printPart)).run R.ctx >>= fun d => pure (Layout.displayGrammarLayout d))) _
  simp only [Prog.run_bind, Prog.run_pure]
  refine returns_bind R.env (returns_displayGrammarParts R ds incl excl default) ?_
  exact returns_bind R.env (returns_mapM R.env R.ctx _ _ _ fun c _ =>
    returns_Production_mapM R.env R.ctx _ _ c fun p _ => returns_printPart R p) (returns_pure R.env _)

/-! ## The prose view -/

/-- What the `prose` view says returns the model's `gather`, whatever `d`
stands for a failure. -/
theorem returns_proseParts (R : Transcript) (c : ConstantInfo) (listed unfold : Bool) (d : Layout.Prose Part (Layout.Math Part)) :
    Returns R.env (Prog.run ((proseParts c listed unfold).run R.ctx)) ((eval R (proseParts c listed unfold)).toOption.getD d) := by
  unfold eval proseParts
  rw [run_renderIn_isolated, Model.run_isolated]
  exact returns_isolated R.env _ d

/-- What the `prose` view says, printed, returns the notation's prose of it. -/
theorem gatherProse_returns (R : Transcript) (V : SpliceModel.Validator Part) (c : ConstantInfo) (listed unfold : Bool) :
    Returns R.env (Prog.run ((gatherProse c listed unfold).run R.ctx))
      ((Notation.ofTranscript R V).prose ((eval R (proseParts c listed unfold)).toOption.getD default)) := by
  unfold gatherProse
  simp only [ReaderT.run_bind, Prog.run_bind]
  refine returns_bind R.env (returns_proseParts R c listed unfold default) ?_
  exact returns_Prose_mapM R.env R.ctx _ _ _ _ (returns_printText R V) (fun d => by
    simp only [ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind R.env (returns_Math_mapM R.env R.ctx _ _ d fun p _ => returns_printPart R p)
      (returns_pure R.env _)) _

/-- **The prose view prints what it says.** Whatever the `prose` view
returns is the prose layout of the parts the model's development says,
each printed by the model's notation. -/
theorem proseView_returns (R : Transcript) (V : SpliceModel.Validator Part) (c : ConstantInfo) (width : Nat)
    (opts : Array (String × String)) :
    Returns R.env (Prog.run ((proseView c width opts).run R.ctx))
      (Layout.proseLayout R.ctx.seriesComma ((Notation.ofTranscript R V).prose
        ((eval R (proseParts c (opts.any (· == ("items", "list"))) (opts.any (·.1 == "unfold")))).toOption.getD
          default))) := by
  unfold proseView
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind]
  refine returns_bind R.env (gatherProse_returns R V c _ _) ?_
  cases hp : R.ctx.problems with
  | none => exact returns_pure R.env _
  | some problems =>
    refine returns_run_ite R.env R.ctx _ (returns_pure R.env _) ?_
    simp only [ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact returns_bind R.env (returns_unit R.env _) (returns_pure R.env _)

/-- **The prose view is adequate.** When the extractor's `prose` view of a
declaration, under a prose view's options, answers `t`, from any state, in
the view's context, the model's development rendered in the model's
notation has `t` as that view. -/
theorem prose_adequate (R : Transcript) (E : Meta) (V : View → SpliceModel.Validator Part) {c : ConstantInfo} {extra : Array (String × String)}
    {width : Nat} {v : View} (hv : (parseViewSpec v).base = "prose")
    {u : Layout.Prose Part (Layout.Math Part)} (hu : (Development.ofEnv E R width).gather v (.decl c extra) = some u)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((proseView c width (specOf v extra).opts).run (R.view v).ctx)) = (.ok t, s')) :
    (Development.ofEnv E R width).render (Notation.ofRules R V) v (.decl c extra) = some [.gen t] := by
  rw [proseView_returns (R.view v) (V v) c width _ s t s' ht]
  have h := SpliceModel.Development.render_prose (Development.ofEnv E R width) (Notation.ofRules R V) hv (.decl c extra)
  have hu' : (eval (R.view v) (proseOf v c extra)).toOption = some u := hu
  rw [hu] at h
  unfold proseOf at hu'
  rw [hu']
  exact h

/-! ## The rules view -/

/-- What a `rules` figure shows returns its parts, whatever `d` stands for a
failure. -/
theorem returns_rulesParts (R : Transcript) (cs : Array Name) (d : List (Layout.Item Part)) :
    Returns R.env (Prog.run ((rulesParts cs).run R.ctx)) ((eval R (rulesParts cs)).toOption.getD d) := by
  unfold eval rulesParts
  rw [run_renderIn_isolated, Model.run_isolated]
  exact returns_isolated R.env _ d

/-- What a `rules` figure shows, printed, returns its items with each
formula the notation's text. -/
theorem gatherRules_returns (R : Transcript) (V : SpliceModel.Validator Part) (cs : Array Name) :
    Returns R.env (Prog.run ((gatherRules cs).run R.ctx))
      (((eval R (rulesParts cs)).toOption.getD default).map (Layout.Item.map (Notation.ofTranscript R V).text)) := by
  unfold gatherRules
  simp only [ReaderT.run_bind, Prog.run_bind]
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
theorem rulesView_returns (R : Transcript) (V : SpliceModel.Validator Part) (cs : Array Name)
    {items : List (Layout.Item Part)} (h0 : eval R (rulesParts cs) = .ok items)
    {qs : List (Layout.Rule Part)} (h1 : rulesOf items = some qs) :
    Returns R.env (Prog.run ((rulesView cs).run R.ctx))
      (Layout.figureLayout (Layout.ruleItems (qs.map (Layout.Rule.map (Notation.ofTranscript R V).text)))) := by
  unfold rulesView
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind]
  rw [← rulesOf_map _ items qs h1]
  have h2 : (eval R (rulesParts cs)).toOption.getD default = items := by rw [h0]; rfl
  rw [← h2]
  refine returns_bind R.env (gatherRules_returns R V _) ?_
  cases hp : R.ctx.problems with
  | none => exact returns_pure R.env _
  | some problems =>
    rw [ReaderT.run_bind, Prog.run_bind]
    exact returns_bind R.env (returns_unit R.env _) (returns_pure R.env _)

/-- **The rules view is adequate.** When the extractor's `rules` view of
the constructors a rules view of a statement (a declaration, or a group of
rules) selects answers `t`, from any state, in the view's context, and
every name is a constructor, the model's development rendered in the
model's notation has `t` as that view. -/
theorem rules_adequate (R : Transcript) (E : Meta) (V : View → SpliceModel.Validator Part) {width : Nat}
    {S : Stmt} {v : View} (hv : (parseViewSpec v).base = "rules") {cs : Array Name}
    (hcs : rulesCtors v S = some cs)
    {qs : List (Layout.Rule Part)} (hq : (Development.ofEnv E R width).ctors v S = some qs)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((rulesView cs).run (R.view v).ctx)) = (.ok t, s')) :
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
