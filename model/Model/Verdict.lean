/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Adequacy
import SpliceModel.GrammarPruning

/-!
# The verdict, over programs

Over the views' computations as syntax (docs/verified-extraction.md,
phase H): the data-flow facts of
`readFormula` (`ReadInv`) carried through `checked`, `renderTop` and
`printRead`, and the extractor's decision sound for the model's validator
(`accepts_of_decide`), of the programs run by the interpreter. The laws over the pure host are in `Model.Host`.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

theorem satisfies_run_ite {α : Type} (env : Env) (c : Ctx Prog) (p : Prop) [Decidable p]
    {x y : RenderIn Prog α} {P : α → Prop} (hx : Satisfies env (Prog.run (x.run c)) P)
    (hy : Satisfies env (Prog.run (y.run c)) P) : Satisfies env (Prog.run ((if p then x else y).run c)) P := by
  by_cases h : p <;> simp [h, hx, hy]

/-- The renderer's `framed`, run, is the host's. -/
theorem run_renderIn_framed {α : Type} (c : Ctx Prog) (x : RenderIn Prog α) :
    Prog.run ((Host.framed x).run c) = Replay.framed (Prog.run (x.run c)) :=
  Prog.run_framed (x.run c)

/-! ## What a reading records of its run -/

/-- The notation's productions in a context: those of the grammar it
validates in (`Entry.validatingCtx` and `ReplayRun.runView` set it to the
notation grammar of the rules in scope), or of that grammar. -/
def baseProds (c : Ctx Prog) : Array Validate.Prod :=
  (c.grammar.getD (Validate.notationGrammar c.rules c.variant c.callVars c.subscriptVars c.casesMatch
    c.listLiterals)).prods.map (·.1)

/-- What `readFormula` records holds of the text it read: the text is the
document's; the readings and flags are the shared parser's, on the text's
tokens, in the formula's grammar, at its sort; and the formula's grammar is
the notation's productions pruned to the text's tokens, with the atoms
(`Validate.formulaGrammar`). -/
def ReadInv (c : Ctx Prog) (d : Layout.Doc) (r : Read) : Prop :=
  r.tex = d.render 100000 ∧
    (r.rs, r.flags) = Validate.readBackWith Validate.algebra r.g (Validate.tokenize r.tex) r.sort ∧
    r.g = Validate.formulaGrammar (baseProds c) (Render.leaves r.atoms) (Validate.tokenize r.tex)

/-- The invariant depends on the context only through the notation's
productions. -/
theorem ReadInv.congr {c c' : Ctx Prog} (h : baseProds c' = baseProds c) {d : Layout.Doc} {r : Read}
    (hr : ReadInv c' d r) : ReadInv c d r := by
  unfold ReadInv at hr ⊢
  rw [h] at hr
  exact hr

theorem readFormula_inv (env : Env) (c : Ctx Prog) (e : Expr) (d : Layout.Doc) (atoms : Array Atom) (retry : Bool) :
    Satisfies env (Prog.run ((readFormula e d atoms retry).run c)) fun p => ReadInv c d p.1 := by
  unfold readFormula
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind]
  refine satisfies_bind env (satisfies_true env _) fun t0 _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun h₀ _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun sort _ => ?_
  rcases hs : Validate.readBackSteps _ (Validate.tokenize (d.render 100000)) sort with ⟨rs, flags, steps⟩
  have hinv : ReadInv c d
      { tex := d.render 100000, atoms := atoms, sort := sort,
        g := Validate.formulaGrammar ((c.grammar.getD (Validate.notationGrammar c.rules c.variant c.callVars
          c.subscriptVars c.casesMatch c.listLiterals)).prods.map fun x => x.1) (Render.leaves atoms)
          (Validate.tokenize (d.render 100000)),
        rs := rs, flags := flags, judged := #[], timedOut := false, alike := false, retry } := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [Validate.readBackSteps, Validate.readBackWith] at hs ⊢
    simp only [Prod.mk.injEq] at hs
    rw [← hs.1, ← hs.2.1]
  refine satisfies_bind env (satisfies_true env _) fun tParsed _ => ?_
  refine satisfies_run_ite env _ _ (satisfies_pure env hinv) ?_
  refine satisfies_bind env (satisfies_true env _) fun debug _ => ?_
  simp only [Prog.andThen_done_left, Prog.readerT_bind_apply, Prog.run_bind]
  refine satisfies_bind env (satisfies_true env _) fun res _ => ?_
  cases res with
  | error msg =>
    refine satisfies_run_ite env _ _ ?_ (satisfies_pure env hinv)
    simp only [ReaderT.run_bind, Prog.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun _ _ => satisfies_pure env hinv
  | ok et =>
    rcases et with ⟨e', typed⟩
    simp only [Prog.readerT_bind_apply, Prog.run_bind]
    refine satisfies_bind env (satisfies_true env _) fun free _ => ?_
    exact satisfies_bind env (satisfies_true env _) fun judged _ => satisfies_pure env hinv

theorem validateWith_inv (env : Env) (c : Ctx Prog) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (problems : Cell Prog (Array String)) (retry : Bool) :
    Satisfies env (Prog.run ((validateWith e d atoms problems retry).run c)) fun p => ReadInv c d p.2.1 := by
  unfold validateWith
  simp only [ReaderT.run_bind, Prog.run_bind, run_renderIn_framed]
  refine satisfies_bind env (satisfies_framed env (readFormula_inv env c e d atoms retry)) fun ⟨rd, f⟩ hrd => ?_
  exact satisfies_bind env (satisfies_true env _) fun v _ => satisfies_pure env hrd

theorem validate_inv (env : Env) (c : Ctx Prog) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (problems : Cell Prog (Array String)) (retry : Bool) :
    Satisfies env (Prog.run ((validate e d atoms problems retry).run c)) fun p => ReadInv c d p.2 := by
  unfold validate
  simp only [ReaderT.run_bind, Prog.run_bind]
  exact satisfies_bind env (validateWith_inv env c e d atoms problems retry) fun ⟨_, _, _⟩ h => satisfies_pure env h

/-- The text the levels end on, best or first, keeps the invariant. -/
theorem levels_pick_inv {c : Ctx Prog} {first : Layout.Doc × Read × Found} (hfirst : ReadInv c first.1 first.2.1)
    {d : Layout.Doc} {r : Read} {f : Found} (hr : ReadInv c d r) {v : Render.Verdict}
    {best : Option (Layout.Doc × Read × Found)} (hb : ∀ b, best = some b → ReadInv c b.1 b.2.1) :
    (∀ b, (if v == .open && best.isNone then some (d, r, f) else best) = some b → ReadInv c b.1 b.2.1) ∧
      ReadInv c ((if v == .open && best.isNone then some (d, r, f) else best).getD first).1
        ((if v == .open && best.isNone then some (d, r, f) else best).getD first).2.1 := by
  have hb' : ∀ b, (if v == .open && best.isNone then some (d, r, f) else best) = some b →
      ReadInv c b.1 b.2.1 := by
    intro b h
    split at h
    · cases h; exact hr
    · exact hb b h
  refine ⟨hb', ?_⟩
  cases h : (if v == .open && best.isNone then some (d, r, f) else best) with
  | none => exact hfirst
  | some b => exact hb' b h

theorem levels_inv (env : Env) (c : Ctx Prog) (e : Expr) (problems : Cell Prog (Array String))
    (renderAt : Nat → RenderIn Prog (Layout.Doc × Array Atom)) (first : Layout.Doc × Read × Found)
    (hfirst : ReadInv c first.1 first.2.1) :
    ∀ (left level : Nat) (d : Layout.Doc) (atoms : Array Atom) (v : Render.Verdict)
      (r : Read) (f : Found) (best : Option (Layout.Doc × Read × Found)), ReadInv c d r →
      (∀ b, best = some b → ReadInv c b.1 b.2.1) →
      Satisfies env (Prog.run ((checked.levels e problems renderAt first left level d atoms v r f best).run c))
        fun p => ReadInv c p.1 p.2
  | 0, level, d, atoms, v, r, f, best, hr, hb => by
    unfold checked.levels
    refine satisfies_run_ite env _ _ (satisfies_pure env hr) ?_
    have hsel := (levels_pick_inv (v := v) (f := f) hfirst hr hb).2
    rcases hbd : (if v == .open && best.isNone then some (d, r, f) else best).getD first with ⟨db, rb, fb⟩
    rw [hbd] at hsel
    simp only [hbd, ReaderT.run_bind, Prog.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun _ _ => satisfies_pure env hsel
  | left + 1, level, d, atoms, v, r, f, best, hr, hb => by
    have hb' := (levels_pick_inv (v := v) (f := f) hfirst hr hb).1
    unfold checked.levels
    refine satisfies_run_ite env _ _ (satisfies_pure env hr) ?_
    simp only [ReaderT.run_bind, Prog.run_bind]
    refine satisfies_bind env (satisfies_true env _) fun t1 _ => ?_
    refine satisfies_bind env (satisfies_true env _) fun ⟨d', atoms'⟩ _ => ?_
    refine satisfies_bind env (satisfies_true env _) fun now _ => ?_
    refine satisfies_run_ite env _ _ (levels_inv env c e problems renderAt first hfirst left _ d atoms v r f _ hr hb') ?_
    simp only [ReaderT.run_bind, Prog.run_bind, run_withReader]
    refine satisfies_bind env (validateWith_inv env _ e d' atoms' problems true) fun ⟨v', r', f'⟩ hr' => ?_
    exact levels_inv env c e problems renderAt first hfirst left _ d' atoms' v' r' f' _ (ReadInv.congr rfl hr') hb'

theorem checked_inv (env : Env) (c : Ctx Prog) (e : Expr) (problems : Cell Prog (Array String))
    (renderAt : Nat → RenderIn Prog (Layout.Doc × Array Atom)) :
    Satisfies env (Prog.run ((checked e problems renderAt).run c)) fun p => ReadInv c p.1 p.2 := by
  unfold checked
  simp only [ReaderT.run_bind, Prog.run_bind, run_read, pure_bind]
  refine satisfies_bind env (satisfies_true env _) fun t0 _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun ⟨d₀, atoms₀⟩ _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun now _ => ?_
  refine satisfies_bind env (validateWith_inv env c e d₀ atoms₀ problems _) fun ⟨v, r, f⟩ hr => ?_
  exact levels_inv env c e problems renderAt (d₀, r, f) hr _ _ d₀ atoms₀ v r f none hr fun _ h => by cases h

theorem renderTop_inv (env : Env) (c : Ctx Prog) (e : Expr) :
    Satisfies env (Prog.run ((renderTop e).run c)) fun p => ∀ r, p.2 = some r → ReadInv c p.1 r := by
  unfold renderTop
  simp only [ReaderT.run_bind, run_read, pure_bind]
  cases hp : c.problems with
  | none =>
    simp only [ReaderT.run_bind, Prog.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun d _ => satisfies_pure env fun r h => by cases h
  | some problems =>
    cases ha : c.atoms with
    | some atoms =>
      simp only [ReaderT.run_bind, Prog.run_bind]
      exact satisfies_bind env (satisfies_true env _) fun d _ => satisfies_pure env fun r h => by cases h
    | none =>
      simp only [ReaderT.run_bind, Prog.run_bind]
      refine satisfies_bind env (checked_inv env c e problems _) fun ⟨d, r⟩ hr => ?_
      exact satisfies_pure env fun r' h => by cases h; exact hr

/-- Opening a binder keeps the notation's productions of the context. -/
theorem withBinder_inv {α : Type} (env : Env) (c₀ c : Ctx Prog) (hc : baseProds c = baseProds c₀) (n : Name)
    (bi : BinderInfo) (t : Expr) {k : Expr → RenderIn Prog α} {P : α → Prop}
    (hk : ∀ x c', baseProds c' = baseProds c₀ → Satisfies env (Prog.run ((k x).run c')) P) :
    Satisfies env (Prog.run ((withBinder n bi t k).run c)) P := by
  show Satisfies env (Prog.run (Host.withLocal n bi t fun x =>
    (k x).run { c with scope := c.scope.push (x.fvarId!, n, t) })) P
  rw [Prog.run_withLocal]
  exact satisfies_withLocal env n bi t fun x => hk x _ hc

theorem withPart_go_inv {α : Type} (env : Env) (c₀ : Ctx Prog) (p : Part) {k : Expr → RenderIn Prog α}
    {P : α → Prop} (hk : ∀ x c', baseProds c' = baseProds c₀ → Satisfies env (Prog.run ((k x).run c')) P) :
    ∀ (n : Nat) (i : Nat) (xs : Array Expr) (c : Ctx Prog), baseProds c = baseProds c₀ → p.scope.size - i ≤ n →
      Satisfies env (Prog.run ((withPart.go p k i xs).run c)) P := by
  intro n
  induction n with
  | zero =>
    intro i xs c hc hn
    rw [withPart.go]
    have : ¬ i < p.scope.size := by omega
    simp only [this, ↓reduceDIte, run_withReader]
    exact hk _ _ hc
  | succ n ih =>
    intro i xs c hc hn
    rw [withPart.go]
    split
    · exact withBinder_inv env c₀ c hc _ _ _ fun x c' hc' => ih (i + 1) (xs.push x) c' hc' (by omega)
    · simp only [run_withReader]
      exact hk _ _ hc

/-- Opening a part's scope keeps the notation's productions of the context. -/
theorem withPart_inv {α : Type} (env : Env) (c : Ctx Prog) (p : Part) {k : Expr → RenderIn Prog α} {P : α → Prop}
    (hk : ∀ x c', baseProds c' = baseProds c → Satisfies env (Prog.run ((k x).run c')) P) : Satisfies env (Prog.run ((withPart p k).run c)) P :=
  withPart_go_inv env c p hk _ 0 #[] c rfl (Nat.le_refl _)

/-- What a part's printing records of its text holds of it, for the
transcript's context. -/
theorem printRead_inv (R : Transcript) (q : Part) {d : Layout.Doc} {r : Read}
    (h : eval R (printRead q) = .ok (d, some r)) : ReadInv R.ctx d r := by
  unfold eval printRead at h
  rw [run_renderIn_isolated] at h
  have hs := satisfies_isolated R.env (withPart_inv R.env R.ctx q fun x c' hc' =>
    (renderTop_inv R.env c' x).mono fun p hp r hr => ReadInv.congr hc' (hp r hr))
  rcases hr : Replay.run R.env (initial R.env) (Replay.isolated (Prog.run ((withPart q renderTop).run R.ctx))) with ⟨res, s'⟩
  rw [hr] at h
  simp only at h
  subst h
  exact hs _ _ _ hr r rfl

/-! ## The validator the transcript gives, and the decision's soundness -/

/-- What a part's printing read back: of the final text, when the print
succeeded under validation. -/
def readOf (R : Transcript) (q : Part) : Option Read :=
  match eval R (printRead q) with
  | .ok (_, r) => r
  | .error _ => none

/-- The validator the transcript gives: Lean's sorts; of each part, the grammar
and the sort its text was read in, and a reading judged well typed, or
agreeing with the part, when the extractor judged it so (`Read.judged`). -/
def Validator.ofTranscript (R : Transcript) : SpliceModel.Validator Part :=
  { A := Validate.algebra,
    grammar := fun q => ((readOf R q).map (·.g)).getD default,
    sort := fun q => ((readOf R q).map (·.sort)).getD "",
    typed := fun q rd => (readOf R q).any fun r => r.judged.any fun j => j.reading == rd && j.typed,
    denotes := fun q rd => (readOf R q).any fun r => r.judged.any fun j => j.reading == rd && j.agrees }

/-- The validator the transcript gives at each view: the transcript's, in the
view's context. -/
def Validator.ofRules (R : Transcript) : View → SpliceModel.Validator Part := fun v => Validator.ofTranscript (R.view v)

/-- **The decision is sound.** When `decide` finds no problem with what was
read and answers `done`, exactly one reading is judged well typed, the
parser raised no flag, and that reading is judged to agree with the
formula. -/
theorem decide_accepts (r : Read) (hd : (Render.decide r).verdict = .done) (hp : (Render.decide r).problem = none) :
    ∃ rd, r.typed.toList = [rd] ∧
      r.flags.any = false ∧ (r.judged.any fun j => j.reading == rd && j.agrees) = true := by
  obtain ⟨dec, hdec⟩ : ∃ dec, Render.decide r = dec := ⟨_, rfl⟩
  rw [hdec] at hd hp
  rw [Render.decide] at hdec
  by_cases hts : (Validate.tokenize r.tex).isEmpty = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hts)] at hdec
    subst hdec
    cases hp
  rw [ite_eq_right_of_eq_false _ _ (eq_false hts)] at hdec
  split at hdec
  · subst hdec; cases hp
  split at hdec
  · subst hdec; cases hp
  rename_i htimed first second hnot
  split at hdec
  · subst hdec; cases hp
  split at hdec
  · subst hdec; cases hp
  split at hdec
  · subst hdec; cases hp
  split at hdec
  · subst hdec; cases hp
  split at hdec
  · subst hdec; cases hp
  split at hdec
  · subst hdec; cases hp
  rename_i hover hpruned hcut hlists hempty halike
  split at hdec
  · split at hdec <;> subst hdec
    · cases hd
    · cases hp
  · rename_i x hx
    split at hdec
    · subst hdec; cases hp
    · rename_i j hj
      split at hdec
      · subst hdec
        split at hd <;> cases hd
      · split at hdec
        · rename_i hagrees
          subst hdec
          refine ⟨x, ?_, ?_, ?_⟩
          · -- the first reading is `x` and there is no second
            have h1 : r.typed[1]? = none := by
              cases h : r.typed[1]? with
              | none => rfl
              | some b => exact absurd (hnot x b hx h) (by simp)
            have hsize : r.typed.size = 1 := by
              have := (Array.getElem?_eq_some_iff.mp hx).1
              have := Array.getElem?_eq_none_iff.mp h1
              omega
            obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (by simpa using hsize : r.typed.toList.length = 1)
            have : r.typed.toList[0]? = some x := by rw [Array.getElem?_toList]; exact hx
            rw [ha] at this
            cases this
            exact ha
          · simp only [Validate.Flags.any, hover, hpruned, hcut, hlists]
            rfl
          · have hmem := Array.mem_of_find?_eq_some hj
            have hpj := Array.find?_some hj
            simp only [Bool.and_eq_true] at hpj
            exact Array.any_eq_true'.mpr ⟨j, hmem, by simp [hpj.1, hagrees]⟩
        · split at hdec
          · subst hdec; cases hp
          · split at hdec <;> subst hdec
            · cases hd
            · cases hp


/-- Evaluating a map. -/
theorem eval_map {α β : Type} (R : Transcript) (f : α → β) (x : RenderIn Prog α) :
    eval R (f <$> x) = (eval R x).map f := by
  unfold eval
  simp only [ReaderT.run_map, Prog.run_map, Replay.run_map]
  rcases h : Replay.run R.env (initial R.env) (Prog.run (x.run R.ctx)) with ⟨res, s'⟩
  cases res <;> rfl

/-- The notation prints a part as the document its printing returned. -/
theorem print_eq (R : Transcript) (q : Part) {d : Layout.Doc} {r : Option Read}
    (h : eval R (printRead q) = .ok (d, r)) : print R q = d := by
  unfold print printPart
  rw [eval_map, h]
  rfl

/-- **A formula the extractor validates, the transcript's validator accepts.**
When a part's printing succeeds under validation and the decision on what
was read back is `done` with no problem, the validator the transcript gives
accepts the text printed as the part: in the text's grammar at its sort,
exactly one reading is well typed, that reading denotes the part, and the
parser raised no flag. -/
theorem accepts_of_decide (R : Transcript) (q : Part) {d : Layout.Doc} {r : Read}
    (h : eval R (printRead q) = .ok (d, some r))
    (hd : (Render.decide r).verdict = .done) (hp : (Render.decide r).problem = none) :
    (Validator.ofTranscript R).Accepts ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q := by
  obtain ⟨htex, hrb, -⟩ := printRead_inv R q h
  obtain ⟨rd, h1, h2, h3⟩ := decide_accepts r hd hp
  have hro : readOf R q = some r := by unfold readOf; rw [h]
  have htext : (Notation.ofTranscript R (Validator.ofTranscript R)).text q = (d.render 100000).toList := by
    simp only [SpliceModel.Notation.text, Notation.ofTranscript, print_eq R q h]
  rw [htext]
  unfold SpliceModel.Validator.Accepts SpliceModel.Validator.tokens
  rw [String.ofList_toList, ← htex]
  simp only [Validator.ofTranscript, hro, Option.map_some, Option.getD_some, Option.any_some]
  rw [← hrb]
  exact ⟨rd, h1, h2, h3⟩

/-! ## The notation's grammar with the atoms

The transcript's validator reads a part's formula in the formula's grammar
(`Validate.formulaGrammar`): the notation's productions whose tokens all
occur in it, and its atoms. `SpliceModel.GrammarPruning` shows a reading in
the notation's grammar with the atoms is one in the formula's, so a formula
the transcript's validator accepts reads only as its part in the unpruned
grammar (`readsOnly_unpruned`), for a notation whose productions are
`Prunable`. -/

/-- What the pruning asks of the notation's productions: none names a
variable (the atoms do), and a coercion is one hole, as `Validate.ofRule`
makes them (`coercion` is set exactly when the symbols are one hole). -/
def Prunable (ps : Array Validate.Prod) : Prop :=
  ∀ p ∈ ps, p.isVar = false ∧ (p.coercion = true → ∃ s pr, p.syms = [.hole s pr])

theorem present_of_hole {ts : Array String} {p : Validate.Prod} {s : String} {pr : Nat}
    (h : p.syms = [.hole s pr]) : Validate.present ts p = true := by
  simp [Validate.present, h]

/-- The grammar of a part's formula, unpruned: the notation's productions
and the part's atoms. -/
def unprunedGrammar (R : Transcript) (q : Part) : Validate.Grammar :=
  Validate.Grammar.of (baseProds R.ctx ++ Render.leaves (((readOf R q).map (·.atoms)).getD #[]))

/-- The transcript's validator, reading in the unpruned grammar. -/
def Validator.unpruned (R : Transcript) : SpliceModel.Validator Part :=
  { Validator.ofTranscript R with grammar := unprunedGrammar R }

/-- The unpruned grammar is the context's notation grammar extended with
the atoms, when the context validates in a grammar of productions (as
`notationGrammar` is). -/
theorem unprunedGrammar_eq_extend (R : Transcript) (q : Part) (qs : Array Validate.Prod)
    (h : R.ctx.grammar = some (Validate.Grammar.of qs)) :
    unprunedGrammar R q = (Validate.Grammar.of qs).extend (Render.leaves (((readOf R q).map (·.atoms)).getD #[])) := by
  unfold unprunedGrammar baseProds
  rw [h, Option.getD_some, SpliceModel.of_prods_fst, SpliceModel.of_append]

/-- **A formula the transcript's validator accepts reads only as its part in
the notation's grammar with the atoms.** -/
theorem readsOnly_unpruned (R : Transcript) (q : Part) (hpr : Prunable (baseProds R.ctx))
    (h : (Validator.ofTranscript R).Accepts ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q) :
    (Validator.unpruned R).ReadsOnly ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q := by
  cases hro : readOf R q with
  | none =>
    exfalso
    obtain ⟨rd, h1, -, -⟩ := h
    have hf : ∀ l : List Validate.Reading, l.filter (fun _ => false) = [] := fun l => by
      induction l <;> simp [*]
    simp [Validator.ofTranscript, hro, hf] at h1
  | some r =>
    have hev : ∃ d, eval R (printRead q) = .ok (d, some r) := by
      unfold readOf at hro
      split at hro
      · rename_i d r' he
        cases hro
        exact ⟨d, he⟩
      · cases hro
    obtain ⟨d, he⟩ := hev
    obtain ⟨htex, -, hg⟩ := printRead_inv R q he
    have htext : (Notation.ofTranscript R (Validator.ofTranscript R)).text q = (d.render 100000).toList := by
      simp only [SpliceModel.Notation.text, Notation.ofTranscript, print_eq R q he]
    have htoks : SpliceModel.Validator.tokens ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) =
        Validate.tokenize r.tex := by
      rw [htext]
      unfold SpliceModel.Validator.tokens
      rw [String.ofList_toList, ← htex]
    have hg' : (Validator.ofTranscript R).grammar q = Validate.formulaGrammar (baseProds R.ctx) (Render.leaves r.atoms)
        (SpliceModel.Validator.tokens ((Notation.ofTranscript R (Validator.ofTranscript R)).text q)) := by
      rw [htoks]
      simp only [Validator.ofTranscript, hro, Option.map_some, Option.getD_some]
      exact hg
    have hu : unprunedGrammar R q = Validate.Grammar.of (baseProds R.ctx ++ Render.leaves r.atoms) := by
      simp [unprunedGrammar, hro]
    rintro rd ⟨σ, hexp⟩ hty
    show _ = true
    refine SpliceModel.Validator.accepts_readsOnly_unpruned (Validator.ofTranscript R) (baseProds R.ctx)
      (Render.leaves r.atoms) hg' (fun p hp => (hpr p hp).1) (fun p hp hc => ?_) h rd σ ?_ hty
    · obtain ⟨s, pr, hs⟩ := (hpr p hp).2 hc
      exact present_of_hole hs
    · have hexp' : SpliceModel.Exp (Validator.ofTranscript R).A (unprunedGrammar R q)
          (SpliceModel.Validator.tokens ((Notation.ofTranscript R (Validator.ofTranscript R)).text q))
          ((Validator.ofTranscript R).sort q) 0 none (unprunedGrammar R q).chain0 0
          (SpliceModel.Validator.tokens ((Notation.ofTranscript R (Validator.ofTranscript R)).text q)).size rd σ := hexp
      rw [hu] at hexp'
      exact hexp'

/-- The one-hole test of `Validate.ruleProd`: when it answers, the symbols
are one hole. -/
theorem coercion_hole (syms : Array Validate.Sym) (h : (match syms with | #[.hole ..] => true | _ => false) = true) :
    ∃ s pr, syms.toList = [.hole s pr] := by
  rcases syms with ⟨_ | ⟨x, _ | ⟨y, l⟩⟩⟩
  · cases h
  · cases x with
    | hole s pr => exact ⟨s, pr, rfl⟩
    | tok _ => cases h
    | var => cases h
    | list _ _ _ => cases h
  · cases h

/-- A production `Validate.ofRule` makes names no variable, and is a
coercion only when its symbols are one hole. -/
theorem ofRule_prunable (r : NotationRule) (p : Validate.Prod) (h : Validate.ofRule r = some p) :
    p.isVar = false ∧ (p.coercion = true → ∃ s pr, p.syms = [.hole s pr]) := by
  unfold Validate.ofRule at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨name, syms, chain, shownVars, vars⟩, -, rfl⟩ := h
  exact ⟨rfl, fun hc => coercion_hole syms hc⟩

/-- The built-in forms name no variable and are no coercions. -/
theorem builtins_prunable (call subscript cases lists : Bool) :
    Prunable (Validate.builtins call subscript cases lists) := by
  intro p hp
  cases call <;> cases subscript <;> cases cases <;> cases lists <;> simp [Validate.builtins] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The notation grammar's productions are prunable.** -/
theorem prunable_notationGrammar (rules : Array NotationRule) (variant : Option String)
    (call subscript cases lists : Bool) :
    Prunable ((Validate.notationGrammar rules variant call subscript cases lists).prods.map (·.1)) := by
  unfold Validate.notationGrammar
  rw [SpliceModel.of_prods_fst]
  intro p hp
  rcases Array.mem_append.mp hp with hp | hp
  · obtain ⟨r, -, hr⟩ := Array.mem_filterMap.mp hp
    exact ofRule_prunable r p hr
  · exact builtins_prunable call subscript cases lists p hp

/-- The context's notation productions are prunable when it validates in
the notation grammar of its rules, or in none (`Entry.validatingCtx` and
`ReplayRun.runView` set that grammar). -/
theorem prunable_baseProds (c : Ctx Prog)
    (h : c.grammar = none ∨ c.grammar = some (Validate.notationGrammar c.rules c.variant c.callVars c.subscriptVars
      c.casesMatch c.listLiterals)) : Prunable (baseProds c) := by
  unfold baseProds
  rcases h with h | h <;> rw [h]
  · exact prunable_notationGrammar _ _ _ _ _ _
  · exact prunable_notationGrammar _ _ _ _ _ _

/-- `readsOnly_unpruned` for a transcript whose context validates in the
notation grammar of its rules, as the replay's does. -/
theorem readsOnly_unpruned_of_ctx (R : Transcript) (q : Part)
    (hc : R.ctx.grammar = none ∨ R.ctx.grammar = some (Validate.notationGrammar R.ctx.rules R.ctx.variant
      R.ctx.callVars R.ctx.subscriptVars R.ctx.casesMatch R.ctx.listLiterals))
    (h : (Validator.ofTranscript R).Accepts ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q) :
    (Validator.unpruned R).ReadsOnly ((Notation.ofTranscript R (Validator.ofTranscript R)).text q) q :=
  readsOnly_unpruned R q (prunable_baseProds R.ctx hc) h

/-- `readsOnly_unpruned` at a view: the view's context validates in the
notation grammar of its rules at the view's variant, or not at all
(`Record.ctxAt_grammar`). -/
theorem readsOnly_unpruned_view (R : Transcript) (v : View) (q : Part)
    (h : (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q) :
    (Validator.unpruned (R.view v)).ReadsOnly ((Notation.ofRules R (Validator.ofRules R) v).text q) q :=
  readsOnly_unpruned_of_ctx (R.view v) q (R.ctxAt_grammar v) h

end Imprimatur.Model
