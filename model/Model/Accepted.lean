/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Clean

/-!
# A clean view, the transcript's validator accepts, over programs

Over the views' computations as syntax (docs/verified-extraction.md,
phase H): each view, clean, has every part
the model says checked, of the programs run by the interpreter. The
laws over the pure host are in `Model.Host`.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

theorem passes_run_ite {α : Type} (env : Env) (c : Ctx Prog) (p : Prop) {_ : Decidable p}
    {x y : RenderIn Prog α} {P : α → Prop} (hx : p → Passes env (Prog.run (x.run c)) P)
    (hy : ¬ p → Passes env (Prog.run (y.run c)) P) : Passes env (Prog.run ((if p then x else y).run c)) P := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

/-- A `for` over a list, run. -/
theorem prun_forIn_list {α β : Type} (f : α → β → Prog (ForInStep β)) :
    ∀ (l : List α) (init : β), Prog.run (forIn l init f) = forIn l init fun a b => (Prog.run (f a b) : ReplayM _)
  | [], init => rfl
  | a :: l, init => by
    simp only [List.forIn_cons, Prog.run_bind]
    congr
    funext step
    cases step with
    | done b => rfl
    | yield b => exact prun_forIn_list f l b


theorem passes_mapM' {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop) :
    ∀ (l : List α), (∀ a ∈ l, Passes env (Prog.run ((f a).run c)) fun _ => P a) →
      Passes env (Prog.run ((l.mapM' f).run c)) fun _ => ∀ a ∈ l, P a
  | [], _ => passes_pure env fun _ h => nomatch h
  | a :: l, h => by
    simp only [List.mapM', ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    refine passes_bind env (h a (List.mem_cons_self ..)) fun b => ?_
    refine passes_bind env (passes_mapM' env c f P l fun a ha => h a (List.mem_cons_of_mem _ ha)) fun bs => ?_
    exact passes_pure env fun hl ha x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hl x hx

theorem passes_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (l : List α) (h : ∀ a ∈ l, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    Passes env (Prog.run ((l.mapM f).run c)) fun _ => ∀ a ∈ l, P a := by
  rw [← List.mapM'_eq_mapM]
  exact passes_mapM' env c f P l h

theorem passes_optionMapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (o : Option α) (h : ∀ a ∈ o, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    Passes env (Prog.run ((o.mapM f).run c)) fun _ => ∀ a ∈ o, P a := by
  cases o with
  | none => exact passes_pure env fun a h => by simp at h
  | some a =>
    show Passes env (Prog.run ((f a).run c >>= fun b => pure (some b))) _
    rw [Prog.run_bind]
    refine passes_bind env (h a rfl) fun b => ?_
    exact passes_pure env fun ha x hx => by
      have hx' : some a = some x := hx
      cases hx'
      exact ha

theorem passes_Math_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (u : Layout.Math α) (h : ∀ a ∈ u.parts, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ u.parts, P a := by
  cases u with
  | implication hs x =>
    simp only [Layout.Math.mapM, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    refine passes_bind env (passes_mapM env c f P hs fun a ha => h a (by simp [ha])) fun _ => ?_
    refine passes_bind env (h x (by simp)) fun _ => ?_
    exact passes_pure env fun hx hhs a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hhs a ha
      · rw [List.mem_singleton] at ha; subst ha; exact hx
  | definition n as b =>
    simp only [Layout.Math.mapM, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    refine passes_bind env (passes_mapM env c f P as fun a ha => h a (by simp [ha])) fun _ => ?_
    refine passes_bind env (h b (by simp)) fun _ => ?_
    exact passes_pure env fun hb has a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact has a ha
      · rw [List.mem_singleton] at ha; subst ha; exact hb
  | typed n t =>
    simp only [Layout.Math.mapM, Layout.Math.parts, ReaderT.run_map, Prog.run_map] at h ⊢
    exact passes_map env _ (h t (by simp)) fun _ ht a ha => by rw [List.mem_singleton] at ha; subst ha; exact ht
  | formula x =>
    simp only [Layout.Math.mapM, Layout.Math.parts, ReaderT.run_map, Prog.run_map] at h ⊢
    exact passes_map env _ (h x (by simp)) fun _ hx a ha => by rw [List.mem_singleton] at ha; subst ha; exact hx
  | rule ps x =>
    simp only [Layout.Math.mapM, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    refine passes_bind env (passes_mapM env c f P ps fun a ha => h a (by simp [ha])) fun _ => ?_
    refine passes_bind env (h x (by simp)) fun _ => ?_
    exact passes_pure env fun hx hps a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hps a ha
      · rw [List.mem_singleton] at ha; subst ha; exact hx
  | equations rows =>
    simp only [Layout.Math.mapM, Layout.Math.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
    refine passes_bind env (passes_mapM env c _ (fun p : α × Option α => P p.1 ∧ ∀ a ∈ p.2, P a) rows
      fun (l, r) hlr => ?_) fun _ => ?_
    · simp only [ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
      refine passes_bind env (h l (by simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by simp⟩)) fun _ => ?_
      refine passes_bind env (passes_optionMapM env c f P r fun a ha => h a (by
        simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by cases r <;> simp_all⟩)) fun _ => ?_
      exact passes_pure env fun hr hl => ⟨hl, hr⟩
    · exact passes_pure env fun hrows a ha => by
        simp only [List.mem_flatMap] at ha
        obtain ⟨⟨l, r⟩, hlr, ha⟩ := ha
        have := hrows (l, r) hlr
        rcases List.mem_cons.mp ha with rfl | ha
        · exact this.1
        · exact this.2 a (by cases r <;> simp_all)

theorem passes_VarKind_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) (u : Layout.VarKind α) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ Layout.kindParts u, P a := by
  cases u with
  | ofType ty =>
    simp only [Layout.VarKind.mapM, Layout.kindParts, ReaderT.run_map, Prog.run_map]
    exact passes_map env _ (hf ty) fun _ h a ha => by rw [List.mem_singleton] at ha; subst ha; exact h
  | type => exact passes_pure env fun _ h => nomatch h
  | prop => exact passes_pure env fun _ h => nomatch h

theorem passes_VarGroup_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) (u : Layout.VarGroup α) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ Layout.groupParts u, P a := by
  simp only [Layout.VarGroup.mapM, Layout.groupParts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  refine passes_bind env (passes_mapM env c f P u.names fun a _ => hf a) fun _ => ?_
  refine passes_bind env (passes_VarKind_mapM env c f P hf u.kind) fun _ => ?_
  exact passes_pure env fun hk hn a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact hn a ha
    · exact hk a ha

theorem passes_Hyp_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) (u : Layout.Hyp α) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => P u.formula := by
  simp only [Layout.Hyp.mapM, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  exact passes_bind env (hf u.formula) fun _ => passes_pure env fun h => h

theorem passes_Concl_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    ∀ (u : Layout.Concl α), Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ Layout.Concl.parts u, P a
  | .formula x => by
    simp only [Layout.Concl.mapM, Layout.Concl.parts, ReaderT.run_map, Prog.run_map]
    exact passes_map env _ (hf x) fun _ h a ha => by rw [List.mem_singleton] at ha; subst ha; exact h
  | .conjuncts xs l => by
    simp only [Layout.Concl.mapM, Layout.Concl.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    exact passes_bind env (passes_mapM env c f P xs fun a _ => hf a) fun _ => passes_pure env fun h => h
  | .iff lhs rhs => by
    simp only [Layout.Concl.mapM, Layout.Concl.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    refine passes_bind env (hf lhs) fun _ => ?_
    refine passes_bind env (hf rhs) fun _ => ?_
    exact passes_pure env fun hr hl a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hl
      · exact hr
  | .exists_ w body => by
    simp only [Layout.Concl.mapM, Layout.Concl.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    refine passes_bind env (hf w) fun _ => ?_
    refine passes_bind env (passes_Concl_mapM env c f P hf body) fun _ => ?_
    exact passes_pure env fun hb hw a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hw
      · exact hb a ha

theorem passes_Statement_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) (u : Layout.Statement α) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ Layout.Prose.parts (.statement u : Layout.Prose α (Layout.Math α)), P a := by
  simp only [Layout.Statement.mapM, Layout.Prose.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  refine passes_bind env (passes_mapM env c _ (fun g => ∀ a ∈ Layout.groupParts g, P a) u.vars
    fun g _ => passes_VarGroup_mapM env c f P hf g) fun _ => ?_
  refine passes_bind env (passes_mapM env c _ (fun hy : Layout.Hyp α => P hy.formula) u.hyps
    fun hy _ => passes_Hyp_mapM env c f P hf hy) fun _ => ?_
  refine passes_bind env (passes_Concl_mapM env c f P hf u.concl) fun _ => ?_
  exact passes_pure env fun hc hh hv a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hl
        exact hv g hg a ha
      · obtain ⟨hy, hhy, rfl⟩ := List.mem_map.mp ha
        exact hh hy hhy
    · exact hc a ha

theorem passes_Prose_mapM {α β δ : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β)
    (g : Layout.Math α → RenderIn Prog δ) (P : α → Prop) (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a)
    (hg : ∀ d, Passes env (Prog.run ((g d).run c)) fun _ => ∀ a ∈ d.parts, P a) :
    ∀ (u : Layout.Prose α (Layout.Math α)), Passes env (Prog.run ((u.mapM f g).run c)) fun _ => ∀ a ∈ Layout.Prose.parts u, P a
  | .define d => by
    simp only [Layout.Prose.mapM, Layout.Prose.parts, ReaderT.run_map, Prog.run_map]
    exact passes_map_const env _ (hg d)
  | .statement st => by
    simp only [Layout.Prose.mapM, ReaderT.run_map, Prog.run_map]
    exact passes_map_const env _ (passes_Statement_mapM env c f P hf st)

theorem passes_Rule_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) (ru : Layout.Rule α) :
    Passes env (Prog.run ((ru.mapM f).run c)) fun _ => ∀ a ∈ Layout.Rule.parts ru, P a := by
  simp only [Layout.Rule.mapM, Layout.Rule.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  refine passes_bind env (passes_mapM env c f P ru.premises fun a _ => hf a) fun _ => ?_
  refine passes_bind env (hf ru.concl) fun _ => ?_
  exact passes_pure env fun hc hp a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc
    · exact hp a ha

theorem passes_Item_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (hf : ∀ a, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    ∀ (it : Layout.Item α), Passes env (Prog.run ((it.mapM f).run c)) fun _ => ∀ ru, it = .rule ru → ∀ a ∈ Layout.Rule.parts ru, P a
  | .rule ru => by
    simp only [Layout.Item.mapM, ReaderT.run_map, Prog.run_map]
    exact passes_map env _ (passes_Rule_mapM env c f P hf ru) fun _ h ru' hru => by cases hru; exact h
  | .missing n => passes_pure env fun ru h => nomatch h

/-! ## A part checked -/

/-- A part is checked: its printing under validation succeeds, with what was
read, and logs no problem. Both are functions of the record. -/
def Checked (R : Transcript) (q : Part) : Prop :=
  (∃ d r, eval R (printRead q) = .ok (d, some r)) ∧ (logs R (printRead q)).problems.isEmpty = true

/-- A part checked, the transcript's validator accepts. -/
theorem accepts_of_checked (R : Transcript) (q : Part) (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none)
    (hc : Checked R q) :
    (Validator.ofTranscript R).Accepts ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q := by
  obtain ⟨⟨d, r, h⟩, hl⟩ := hc
  exact accepts_of_clean R q hp ha h hl

/-- `renderTop`, under the host's problems cell with no atoms yet, answers
with what was read. -/
theorem satisfies_renderTop_some (env : Env) (c : Ctx Prog) (e : Expr) (hp : c.problems = some Prog.problemsCell)
    (ha : c.atoms = none) : Satisfies env (Prog.run ((renderTop e).run c)) fun p => p.2.isSome = true := by
  unfold renderTop
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind, hp, ha]
  exact satisfies_bind env (satisfies_true env _) fun ⟨d, r⟩ _ => satisfies_pure env rfl

theorem withBinder_inv' {α : Type} (env : Env) (c₀ c : Ctx Prog) (hp : c.problems = c₀.problems)
    (ha : c.atoms = c₀.atoms) (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → RenderIn Prog α} {P : α → Prop}
    (hk : ∀ x c', c'.problems = c₀.problems → c'.atoms = c₀.atoms → Satisfies env (Prog.run ((k x).run c')) P) :
    Satisfies env (Prog.run ((withBinder n bi t k).run c)) P := by
  show Satisfies env (Prog.run (Host.withLocal n bi t fun x =>
    (k x).run { c with scope := c.scope.push (x.fvarId!, n, t) })) P
  rw [Prog.run_withLocal]
  exact satisfies_withLocal env n bi t fun x => hk x _ hp ha

theorem withPart_go_inv' {α : Type} (env : Env) (c₀ : Ctx Prog) (p : Part) {k : Expr → RenderIn Prog α}
    {P : α → Prop} (hk : ∀ x c', c'.problems = c₀.problems → c'.atoms = c₀.atoms → Satisfies env (Prog.run ((k x).run c')) P) :
    ∀ (n : Nat) (i : Nat) (xs : Array Expr) (c : Ctx Prog), c.problems = c₀.problems → c.atoms = c₀.atoms →
      p.scope.size - i ≤ n → Satisfies env (Prog.run ((withPart.go p k i xs).run c)) P := by
  intro n
  induction n with
  | zero =>
    intro i xs c hp ha hn
    rw [withPart.go]
    have : ¬ i < p.scope.size := by omega
    simp only [this, ↓reduceDIte, run_withReader]
    exact hk _ _ hp ha
  | succ n ih =>
    intro i xs c hp ha hn
    rw [withPart.go]
    split
    · exact withBinder_inv' env c₀ c hp ha _ _ _ fun x c' hp' ha' => ih (i + 1) (xs.push x) c' hp' ha' (by omega)
    · simp only [run_withReader]
      exact hk _ _ hp ha

theorem withPart_inv' {α : Type} (env : Env) (c : Ctx Prog) (p : Part) {k : Expr → RenderIn Prog α}
    {P : α → Prop} (hk : ∀ x c', c'.problems = c.problems → c'.atoms = c.atoms → Satisfies env (Prog.run ((k x).run c')) P) :
    Satisfies env (Prog.run ((withPart p k).run c)) P :=
  withPart_go_inv' env c p hk _ 0 #[] c rfl rfl (Nat.le_refl _)

/-- A part printed, under the host's problems cell with no atoms yet,
passes as checked. -/
theorem passes_printPart (R : Transcript) (q : Part) (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((printPart q).run R.ctx)) fun _ => Checked R q := by
  unfold printPart
  simp only [ReaderT.run_map, Prog.run_map]
  refine passes_map_const R.env _ ?_
  have h3 : Satisfies R.env (Prog.run ((printRead q).run R.ctx)) fun p => p.2.isSome = true := by
    unfold printRead
    rw [run_renderIn_isolated]
    exact satisfies_isolated R.env (withPart_inv' R.env R.ctx q fun x c' hp' ha' =>
      satisfies_renderTop_some R.env c' x (hp'.trans hp) (ha'.trans ha))
  have h1 := passes_isolated_clean R.env (Prog.run ((withPart q renderTop).run R.ctx))
  have h2 := satisfies_isolated_eval R.env (Prog.run ((withPart q renderTop).run R.ctx))
  rw [← run_renderIn_isolated] at h1 h2
  refine (passes_and_satisfies h1 (satisfies_and h2 h3)).mono fun ⟨d, r?⟩ ⟨hc, he, hs⟩ => ⟨?_, hc⟩
  cases r? with
  | none => cases hs
  | some r => exact ⟨d, r, he⟩

/-- A part printed on one line passes as checked. -/
theorem passes_printText (R : Transcript) (q : Part) (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((printText q).run R.ctx)) fun _ => Checked R q := by
  unfold printText
  simp only [ReaderT.run_bind, Prog.run_bind]
  exact passes_bind R.env (passes_printPart R q hp ha) fun _ => passes_pure R.env fun h => h

/-! ## The math view -/

/-- What the `math` view says passes as what the transcript says. -/
theorem passes_mathPartsWith (R : Transcript) (c : ConstantInfo) (opts : Array (String × String)) {u : Layout.Math Part}
    (hu : eval R (mathPartsWith c opts) = .ok u) :
    Passes R.env (Prog.run ((mathPartsWith c opts).run R.ctx)) fun u' => u' = u := by
  have hk : Keeps R.env (Prog.run ((mathPartsWith c opts).run R.ctx)) := by
    unfold mathPartsWith
    rw [run_renderIn_isolated]
    exact keeps_isolated _ _
  refine passes_of_satisfies ((satisfies_of_returns R.env (returns_mathPartsWith R c opts default)).mono
    fun u' h => ?_) hk
  rw [h, hu]
  rfl

theorem keeps_noteShown (env : Env) (c : Ctx Prog) (n : Name) : Keeps env (Prog.run ((noteShown n).run c)) :=
  keeps_run env _

/-- The `math` view, clean, in the view's context, has every part the
transcript says checked. -/
theorem passes_mathViewWith (R : Transcript) (E : Meta) (c : ConstantInfo) (extra : Array (String × String)) (width : Nat) (v : View)
    (hv : (parseViewSpec v).base = "math") {u : Layout.Math Part} (hu : (Development.ofEnv E R width).math v (.decl c extra) = some u) :
    Passes R.env (Prog.run ((mathViewWith c width (specOf v extra).opts).run (R.view v).ctx)) fun _ =>
      ∀ q ∈ u.parts, Checked (R.view v) q := by
  have hu' : (eval (R.view v) (mathOf v c extra)).toOption = some u := hu
  have hu'' : eval (R.view v) (mathPartsWith c (specOf v extra).opts) = .ok u := Except.toOption_eq_some hu'
  unfold mathViewWith
  simp only [specOf_names]
  have body : Passes R.env
      (Prog.run ((do return Layout.mathLayout (← (← mathPartsWith c (specOf v extra).opts).mapM printPart) width :
          RenderIn Prog String).run (R.view v).ctx))
      fun _ => ∀ q ∈ u.parts, Checked (R.view v) q := by
    show Passes R.env (Prog.run ((mathPartsWith c (specOf v extra).opts).run (R.view v).ctx >>= fun u' =>
      (u'.mapM printPart).run (R.view v).ctx >>= fun d => pure (Layout.mathLayout d width))) _
    simp only [Prog.run_bind, Prog.run_pure]
    refine passes_bind R.env (passes_mathPartsWith (R.view v) c _ hu'') fun u' => ?_
    refine passes_bind R.env (passes_Math_mapM R.env (R.view v).ctx _ (Checked (R.view v)) u'
      fun q _ => passes_printPart (R.view v) q (view_problems R v) (view_atoms R v)) fun d => ?_
    exact passes_pure R.env fun hq hu' => hu' ▸ hq
  split
  · simp only [ReaderT.run_bind, run_withReader, viewCtx_full R hv]
    rw [Prog.run_bind]
    exact passes_bind_keeps R.env (keeps_noteShown R.env (R.view v).ctx c.name) fun _ => body
  · simp only [run_withReader, viewCtx_full R hv]
    exact body

/-- **A clean `math` view, the transcript's validator accepts.** When the
extractor's `math` view of a declaration answers, from any state, in the
view's context, with no problem logged, every part the model's development
says the view shows is accepted by the transcript's validator at the view as
the text the model's notation at the view prints. This
is the splicer's `AcceptsView` for a math view, for the view run. -/
theorem math_accepts (R : Transcript) (E : Meta) {c : ConstantInfo} {extra : Array (String × String)} {width : Nat} {v : View}
    (hv : (parseViewSpec v).base = "math") {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((mathViewWith c width (specOf v extra).opts).run (R.view v).ctx)) = (.ok t, s'))
    (hc : s'.logs.problems.isEmpty = true) :
    ∀ u, (Development.ofEnv E R width).math v (.decl c extra) = some u →
      ∀ q ∈ u.parts, (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q := by
  intro u hu q hq
  have h := (passes_mathViewWith R E c extra width v hv hu s _ s' ht hc).2 t rfl q hq
  exact accepts_of_checked (R.view v) q (view_problems R v) (view_atoms R v) h

/-! ## The clauses view -/

theorem passes_Clause_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (u : Layout.Clause α) (h : ∀ a ∈ u.parts, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ u.parts, P a := by
  simp only [Layout.Clause.mapM, Layout.Clause.parts, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure] at h ⊢
  refine passes_bind env (passes_mapM env c _ (fun p : α × Option α => P p.1 ∧ ∀ a ∈ p.2, P a) u.rows
    fun (l, r) hlr => ?_) fun _ => ?_
  · simp only [ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    refine passes_bind env (h l (by simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by simp⟩)) fun _ => ?_
    refine passes_bind env (passes_optionMapM env c f P r fun a ha => h a (by
      simp only [List.mem_flatMap]; exact ⟨(l, r), hlr, by cases r <;> simp_all⟩)) fun _ => ?_
    exact passes_pure env fun hr hl => ⟨hl, hr⟩
  · exact passes_pure env fun hrows a ha => by
      simp only [List.mem_flatMap] at ha
      obtain ⟨⟨l, r⟩, hlr, ha⟩ := ha
      have := hrows (l, r) hlr
      rcases List.mem_cons.mp ha with rfl | ha
      · exact this.1
      · exact this.2 a (by cases r <;> simp_all)

/-- What the `clauses` view says passes as what it says over the transcript. -/
theorem passes_clausesParts (R : Transcript) (ds : Array Name) (types : Option (Array String)) (incl excl : Array String)
    {u : List (Layout.Clause Part)} (hu : eval R (clausesParts ds types incl excl) = .ok u) :
    Passes R.env (Prog.run ((clausesParts ds types incl excl).run R.ctx)) fun u' => u' = u := by
  have hk : Keeps R.env (Prog.run ((clausesParts ds types incl excl).run R.ctx)) := by
    unfold clausesParts
    rw [run_renderIn_isolated]
    exact keeps_isolated _ _
  refine passes_of_satisfies ((satisfies_of_returns R.env (returns_clausesParts R ds types incl excl default)).mono
    fun u' h => ?_) hk
  rw [h, hu]
  rfl

/-- The `clauses` view, clean, has every side of every equation the
transcript says checked. -/
theorem passes_clausesView (R : Transcript) (ds : Array Name) (types : Option (Array String)) (incl excl : Array String)
    {u : List (Layout.Clause Part)} (hu : eval R (clausesParts ds types incl excl) = .ok u)
    (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((clausesView ds types incl excl).run R.ctx)) fun _ =>
      ∀ c ∈ u, ∀ q ∈ c.parts, Checked R q := by
  unfold clausesView
  show Passes R.env (Prog.run ((clausesParts ds types incl excl).run R.ctx >>= fun u' =>
    (u'.mapM (Layout.Clause.mapM printPart)).run R.ctx >>= fun d => pure (Layout.clausesLayout d))) _
  simp only [Prog.run_bind, Prog.run_pure]
  refine passes_bind R.env (passes_clausesParts R ds types incl excl hu) fun u' => ?_
  refine passes_bind R.env (passes_mapM R.env R.ctx _ (fun c : Layout.Clause Part => ∀ q ∈ c.parts, Checked R q) u'
    fun c _ => passes_Clause_mapM R.env R.ctx _ (Checked R) c fun q _ => passes_printPart R q hp ha) fun d => ?_
  exact passes_pure R.env fun hq hu' => hu' ▸ hq

/-- **A clean `clauses` view, the transcript's validator accepts.** When the
extractor's `clauses` view of a statement answers, from any state, in the
view's context, with no problem logged, each side of each equation the
model's development says the view shows is accepted by the transcript's
validator at the view as the text the model's notation at the view prints.
This is the splicer's `AcceptsView` for a clauses view, for the view run. -/
theorem clauses_accepts (R : Transcript) (E : Meta) {width : Nat} {v : View} {S : Stmt}
    {ds : Array Name} {types : Option (Array String)}
    {incl excl : Array String} (hS : clausesOf v S = some (clausesParts ds types incl excl))
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((clausesView ds types incl excl).run (R.view v).ctx)) = (.ok t, s'))
    (hc : s'.logs.problems.isEmpty = true) :
    ∀ u, (Development.ofEnv E R width).clauses v S = some u →
      ∀ c ∈ u, ∀ q ∈ c.parts, (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q := by
  intro u hu c hcu q hq
  have hu' : (eval (R.view v) (clausesParts ds types incl excl)).toOption = some u := by
    have : (Development.ofEnv E R width).clauses v S =
        (clausesOf v S).bind fun x => (eval (R.view v) x).toOption := rfl
    rw [this, hS] at hu
    exact hu
  have h := (passes_clausesView (R.view v) ds types incl excl (Except.toOption_eq_some hu') (view_problems R v)
    (view_atoms R v) s _ s' ht hc).2 t rfl c hcu q hq
  exact accepts_of_checked (R.view v) q (view_problems R v) (view_atoms R v) h

/-! ## The grammar view -/

theorem passes_ProdRow_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (row : Layout.ProdRow α) (h : ∀ a ∈ row.parts, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    Passes env (Prog.run ((row.mapM f).run c)) fun _ => ∀ a ∈ row.parts, P a := by
  cases row with
  | formula pre a post slot =>
    simp only [Layout.ProdRow.mapM, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
    refine passes_bind env (h a (by simp [Layout.ProdRow.parts])) fun _ => ?_
    exact passes_pure env fun hP a' ha' => by
      simp only [Layout.ProdRow.parts, List.mem_singleton] at ha'
      exact ha' ▸ hP
  | text s =>
    simp only [Layout.ProdRow.mapM, ReaderT.run_pure, Prog.run_pure]
    exact passes_pure env fun a ha => by simp [Layout.ProdRow.parts] at ha

theorem passes_Production_mapM {α β : Type} (env : Env) (c : Ctx Prog) (f : α → RenderIn Prog β) (P : α → Prop)
    (u : Layout.Production α) (h : ∀ a ∈ u.parts, Passes env (Prog.run ((f a).run c)) fun _ => P a) :
    Passes env (Prog.run ((u.mapM f).run c)) fun _ => ∀ a ∈ u.parts, P a := by
  simp only [Layout.Production.mapM, ReaderT.run_bind, Prog.run_bind, ReaderT.run_pure, Prog.run_pure]
  refine passes_bind env (passes_mapM env c _ (fun row : Layout.ProdRow α => ∀ a ∈ row.parts, P a) u.rows
    fun row hrow => passes_ProdRow_mapM env c f P row fun a ha => h a (by
      simp only [Layout.Production.parts, List.mem_flatMap]; exact ⟨row, hrow, ha⟩)) fun _ => ?_
  exact passes_pure env fun hrows a ha => by
    simp only [Layout.Production.parts, List.mem_flatMap] at ha
    obtain ⟨row, hrow, ha⟩ := ha
    exact hrows row hrow a ha

/-- What the `grammar|display` view says passes as what it says over the transcript. -/
theorem passes_displayGrammarParts (R : Transcript) (ds : Array Name) (incl excl : Array String)
    {u : List (Layout.Production Part)} (hu : eval R (displayGrammarParts ds incl excl) = .ok u) :
    Passes R.env (Prog.run ((displayGrammarParts ds incl excl).run R.ctx)) fun u' => u' = u := by
  have hk : Keeps R.env (Prog.run ((displayGrammarParts ds incl excl).run R.ctx)) := by
    unfold displayGrammarParts
    rw [run_renderIn_isolated]
    exact keeps_isolated _ _
  refine passes_of_satisfies ((satisfies_of_returns R.env (returns_displayGrammarParts R ds incl excl default)).mono
    fun u' h => ?_) hk
  rw [h, hu]
  rfl

/-- The `grammar|display` view, clean, has every formula of every row the
transcript says checked. -/
theorem passes_displayGrammarView (R : Transcript) (ds : Array Name) (incl excl : Array String)
    {u : List (Layout.Production Part)} (hu : eval R (displayGrammarParts ds incl excl) = .ok u)
    (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((displayGrammarView ds incl excl).run R.ctx)) fun _ =>
      ∀ g ∈ u, ∀ q ∈ g.parts, Checked R q := by
  unfold displayGrammarView
  show Passes R.env (Prog.run ((displayGrammarParts ds incl excl).run R.ctx >>= fun u' =>
    (u'.mapM (Layout.Production.mapM printPart)).run R.ctx >>= fun d => pure (Layout.displayGrammarLayout d))) _
  simp only [Prog.run_bind, Prog.run_pure]
  refine passes_bind R.env (passes_displayGrammarParts R ds incl excl hu) fun u' => ?_
  refine passes_bind R.env (passes_mapM R.env R.ctx _ (fun g : Layout.Production Part => ∀ q ∈ g.parts, Checked R q) u'
    fun g _ => passes_Production_mapM R.env R.ctx _ (Checked R) g fun q _ => passes_printPart R q hp ha) fun d => ?_
  exact passes_pure R.env fun hq hu' => hu' ▸ hq

/-- **A clean `grammar|display` view, the transcript's validator accepts.**
When the extractor's `grammar|display` view of a statement answers, from
any state, in the view's context, with no problem logged, each formula of
each row the model's development says the view shows is accepted by the
transcript's validator at the view as the text the model's notation at the
view prints. This is the splicer's `AcceptsView` for a grammar view, for
the view run. -/
theorem grammar_accepts (R : Transcript) (E : Meta) {width : Nat} {v : View} {S : Stmt}
    {ds : Array Name} {incl excl : Array String} (hS : grammarOf v S = some (displayGrammarParts ds incl excl))
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((displayGrammarView ds incl excl).run (R.view v).ctx)) = (.ok t, s'))
    (hc : s'.logs.problems.isEmpty = true) :
    ∀ u, (Development.ofEnv E R width).grammar v S = some u →
      ∀ g ∈ u, ∀ q ∈ g.parts, (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q := by
  intro u hu g hgu q hq
  have hu' : (eval (R.view v) (displayGrammarParts ds incl excl)).toOption = some u := by
    have : (Development.ofEnv E R width).grammar v S =
        (grammarOf v S).bind fun x => (eval (R.view v) x).toOption := rfl
    rw [this, hS] at hu
    exact hu
  have h := (passes_displayGrammarView (R.view v) ds incl excl (Except.toOption_eq_some hu') (view_problems R v)
    (view_atoms R v) s _ s' ht hc).2 t rfl g hgu q hq
  exact accepts_of_checked (R.view v) q (view_problems R v) (view_atoms R v) h

/-! ## The prose view -/

/-- What the `prose` view says, printed, passes as the notation's prose of
what the transcript says, with every part checked. -/
theorem passes_gatherProse (R : Transcript) (V : SpliceModel.Validator Part) (c : ConstantInfo) (listed unfold : Bool)
    {u : Layout.Prose Part (Layout.Math Part)} (hu : eval R (proseParts c listed unfold) = .ok u)
    (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((gatherProse c listed unfold).run R.ctx)) fun pr =>
      pr = (Notation.ofTranscript R V).prose u ∧ ∀ q ∈ Layout.Prose.parts u, Checked R q := by
  have hs : Satisfies R.env (Prog.run ((gatherProse c listed unfold).run R.ctx)) fun pr => pr = (Notation.ofTranscript R V).prose u := by
    refine (satisfies_of_returns R.env (gatherProse_returns R V c listed unfold)).mono fun pr h => ?_
    rw [h, hu]
    rfl
  refine (passes_and_satisfies ?_ hs).mono fun pr ⟨h1, h2⟩ => ⟨h2, h1⟩
  unfold gatherProse
  simp only [ReaderT.run_bind, Prog.run_bind]
  have hk : Keeps R.env (Prog.run ((proseParts c listed unfold).run R.ctx)) := by
    unfold proseParts
    rw [run_renderIn_isolated]
    exact keeps_isolated _ _
  refine passes_bind R.env (passes_of_satisfies (satisfies_of_returns R.env (returns_proseParts R c listed unfold default)) hk)
    fun u' => ?_
  refine (passes_Prose_mapM R.env R.ctx _ _ (Checked R) (fun q => passes_printText R q hp ha) (fun d => ?_) u').mono
    fun _ hq hu' => ?_
  · simp only [ReaderT.run_bind, Prog.run_bind]
    exact passes_bind R.env (passes_Math_mapM R.env R.ctx _ (Checked R) d fun q _ => passes_printPart R q hp ha)
      fun _ => passes_pure R.env fun h => h
  · rw [hu', hu] at hq
    exact hq

/-- The `prose` view, clean, has a plain sentence and every part the transcript
says checked. -/
theorem passes_proseView (R : Transcript) (V : SpliceModel.Validator Part) (c : ConstantInfo) (extra : Array (String × String)) (width : Nat)
    (v : View) (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none)
    {u : Layout.Prose Part (Layout.Math Part)} (hu : (eval R (proseOf v c extra)).toOption = some u) :
    Passes R.env (Prog.run ((proseView c width (specOf v extra).opts).run R.ctx)) fun _ =>
      ((Notation.ofTranscript R V).prose u).Plain ∧ ∀ q ∈ Layout.Prose.parts u, Checked R q := by
  have hu'' : eval R (proseOf v c extra) = .ok u := Except.toOption_eq_some hu
  unfold proseOf at hu''
  unfold proseView
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind, hp]
  refine passes_bind R.env (passes_gatherProse R V c _ _ hu'' hp ha) fun pr => ?_
  refine passes_run_ite R.env R.ctx _ (fun hpl => ?_) fun hpl => ?_
  · exact passes_pure R.env fun ⟨hpr, hq⟩ => ⟨Layout.Prose.plain_iff.mp (by rw [hpr] at hpl; exact hpl), hq⟩
  · simp only [ReaderT.run_bind, run_liftM]
    exact ppasses_of_pmarks R.env (pmarks_bind_left R.env (pmarks_of_pgrows R.env (pgrows_problemsPush R.env _)))

/-- **A clean `prose` view, the transcript's validator accepts.** When the
extractor's `prose` view of a declaration, under a view's options, answers,
from any state, in the view's context, with no problem logged, the sentence
the model's notation at the view prints of what the development says in
that view is plain, and every part of it is accepted by the transcript's
validator at the view as the text the notation prints.
This is the splicer's `AcceptsView` for a prose view. -/
theorem prose_accepts (R : Transcript) (E : Meta) {c : ConstantInfo} {extra : Array (String × String)} {width : Nat} {v : View}
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((proseView c width (specOf v extra).opts).run (R.view v).ctx)) = (.ok t, s'))
    (hc : s'.logs.problems.isEmpty = true) :
    ∀ u, (Development.ofEnv E R width).gather v (.decl c extra) = some u →
      ((Notation.ofRules R (Validator.ofRules R) v).prose u).Plain ∧
        ∀ q ∈ u.parts, (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q := by
  intro u hu
  have hu' : (eval (R.view v) (proseOf v c extra)).toOption = some u := hu
  obtain ⟨hpl, hq⟩ :=
    (passes_proseView (R.view v) (Validator.ofTranscript (R.view v)) c extra width v (view_problems R v) (view_atoms R v) hu' s _ s' ht hc).2 t rfl
  exact ⟨hpl, fun q hq' => accepts_of_checked (R.view v) q (view_problems R v) (view_atoms R v) (hq q hq')⟩

/-! ## The rules view -/

/-- A figure whose items are all rules is those rules. -/
theorem rulesOf_eq : ∀ (items : List (Layout.Item Part)) (qs : List (Layout.Rule Part)), rulesOf items = some qs →
    items = Layout.ruleItems qs
  | [], qs, h => by
    cases h
    rfl
  | .rule ru :: items, qs, h => by
    simp only [rulesOf, Option.map_eq_some_iff] at h
    obtain ⟨qs', h1, rfl⟩ := h
    simp only [Layout.ruleItems, List.map, rulesOf_eq items qs' h1]
  | .missing _ :: _, _, h => by cases h

/-- What a `rules` figure shows, printed, passes as its items with each
formula the notation's text, and every part of every rule checked. -/
theorem passes_gatherRules (R : Transcript) (V : SpliceModel.Validator Part) (cs : Array Name)
    {items : List (Layout.Item Part)} (h0 : eval R (rulesParts cs) = .ok items)
    {qs : List (Layout.Rule Part)} (h1 : rulesOf items = some qs)
    (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((gatherRules cs).run R.ctx)) fun its =>
      its = Layout.ruleItems (qs.map (Layout.Rule.map (Notation.ofTranscript R V).text)) ∧
        ∀ ru ∈ qs, ∀ q ∈ Layout.Rule.parts ru, Checked R q := by
  have hs : Satisfies R.env (Prog.run ((gatherRules cs).run R.ctx)) fun its =>
      its = Layout.ruleItems (qs.map (Layout.Rule.map (Notation.ofTranscript R V).text)) := by
    refine (satisfies_of_returns R.env (gatherRules_returns R V cs)).mono fun its h => ?_
    rw [h, h0, ← rulesOf_map _ items qs h1]
    rfl
  refine (passes_and_satisfies ?_ hs).mono fun its ⟨h1, h2⟩ => ⟨h2, h1⟩
  unfold gatherRules
  simp only [ReaderT.run_bind, Prog.run_bind]
  have hk : Keeps R.env (Prog.run ((rulesParts cs).run R.ctx)) := by
    unfold rulesParts
    rw [run_renderIn_isolated]
    exact keeps_isolated _ _
  refine passes_bind R.env (passes_of_satisfies (satisfies_of_returns R.env (returns_rulesParts R cs default)) hk)
    fun items' => ?_
  refine (passes_mapM R.env R.ctx _ (fun it => ∀ ru, it = .rule ru → ∀ q ∈ Layout.Rule.parts ru, Checked R q) items'
    fun it _ => passes_Item_mapM R.env R.ctx _ (Checked R) (fun q => passes_printText R q hp ha) it).mono
    fun _ hq hi ru hru => ?_
  rw [hi, h0] at hq
  exact hq (.rule ru) (by rw [show items = Layout.ruleItems qs from rulesOf_eq items qs h1]; exact List.mem_map_of_mem hru) ru rfl

/-- The `rules` view, clean, has every rule the transcript says plain, and every
part of it checked. -/
theorem passes_rulesView (R : Transcript) (V : SpliceModel.Validator Part) (cs : Array Name)
    {items : List (Layout.Item Part)} (h0 : eval R (rulesParts cs) = .ok items)
    {qs : List (Layout.Rule Part)} (h1 : rulesOf items = some qs)
    (hp : R.ctx.problems = some Prog.problemsCell) (ha : R.ctx.atoms = none) :
    Passes R.env (Prog.run ((rulesView cs).run R.ctx)) fun _ =>
      ∀ ru ∈ qs, (ru.map (Notation.ofTranscript R V).text).Plain ∧ ∀ q ∈ Layout.Rule.parts ru, Checked R q := by
  unfold rulesView
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind, hp]
  refine passes_bind R.env (passes_gatherRules R V cs h0 h1 hp ha) fun its => ?_
  simp only [run_forIn_list, prun_forIn_list]
  refine passes_bind R.env (passes_forIn R.env _ (fun it : Layout.Item (List Char) => ∀ ru, it = .rule ru → ru.plain = true)
    (fun it => ?_) its) fun _ => ?_
  · cases it with
    | rule ru =>
      simp only
      refine passes_run_ite R.env R.ctx _ (fun hpl => ?_) fun hpl => ?_
      · exact passes_pure R.env ⟨rfl, fun ru' h => by cases h; exact hpl⟩
      · simp only [ReaderT.run_bind, run_liftM]
        exact ppasses_of_pmarks R.env (pmarks_bind_left R.env (pmarks_of_pgrows R.env (pgrows_problemsPush R.env _)))
    | missing n => exact passes_pure R.env ⟨rfl, fun ru h => nomatch h⟩
  · refine passes_pure R.env fun hplain ⟨hits, hq⟩ ru hru => ⟨?_, hq ru hru⟩
    refine Layout.Rule.plain_iff.mp (hplain _ ?_ _ rfl)
    rw [hits]
    exact List.mem_map_of_mem (List.mem_map_of_mem hru)

/-- **A clean `rules` view, the transcript's validator accepts.** When the
extractor's `rules` view of the constructors a rules view of a statement (a
declaration, or a group of rules) selects answers, from any state, in the
view's context, with no problem logged, every rule the model's development
says the figure shows is plain as the model's notation at the view prints
it, and every part of it is accepted by the transcript's validator at the view
as the text the notation prints. This is the splicer's
`AcceptsView` for a rules view. -/
theorem rules_accepts (R : Transcript) (E : Meta) {width : Nat} {S : Stmt} {v : View} {cs : Array Name}
    (hcs : rulesCtors v S = some cs)
    {s : State} {t : String} {s' : State}
    (ht : Replay.run R.env s (Prog.run ((rulesView cs).run (R.view v).ctx)) = (.ok t, s'))
    (hc : s'.logs.problems.isEmpty = true) :
    ∀ qs, (Development.ofEnv E R width).ctors v S = some qs →
      ∀ ru ∈ qs, (ru.map (Notation.ofRules R (Validator.ofRules R) v).text).Plain ∧
        ∀ q ∈ ru.parts, (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q := by
  intro qs hq ru hru
  have hq₀ : (rulesCtors v S).bind (fun cs => (eval (R.view v) (rulesParts cs)).toOption.bind rulesOf) = some qs := hq
  rw [hcs] at hq₀
  have hq' : (eval (R.view v) (rulesParts cs)).toOption.bind rulesOf = some qs := hq₀
  obtain ⟨items, h0, h1⟩ := Option.bind_eq_some_iff.mp hq'
  obtain ⟨hpl, hc'⟩ := (passes_rulesView (R.view v) (Validator.ofTranscript (R.view v)) _ (Except.toOption_eq_some h0) h1
    (view_problems R v) (view_atoms R v) s _ s' ht hc).2 t rfl ru hru
  exact ⟨hpl, fun q hq'' => accepts_of_checked (R.view v) q (view_problems R v) (view_atoms R v) (hc' q hq'')⟩

end Imprimatur.Model
