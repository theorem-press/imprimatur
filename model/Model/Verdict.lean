/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Adequacy
import SpliceModel.GrammarPruning

/-!
# The verdict: a formula the extractor validates, the model's validator accepts

The splicer's model makes the extractor honest by one clause: a view's
validation is empty exactly when every formula it prints is accepted by the
model's validator (`SpliceModel.Validator.Accepts`: read back in the
grammar at the part's sort, exactly one reading well typed, that reading
denoting the part, the parser raising no flag). This module reads the
validator off the record (`Validator.ofRecord`: the grammar, sort and
judgements of each part's reading are what the extractor's `readFormula`
found, kept with the text by `renderTop`) and proves the extractor's
decision sound for it: when `Render.decide` finds no problem with what was
read, the model's validator accepts
the text as the part (`accepts_of_decide`).

What the theorem rests on is what `Read` records of the run, and the
data-flow facts of `readFormula` (`ReadInv`: the text is the document's,
the readings and flags are the shared parser's on the text's tokens in the
formula's grammar at its sort), carried through `checked`, `renderTop` and
`printRead` by `Satisfies`, the counterpart of `Returns` for a property of
the answer.
-/

namespace Imprimatur.Model

open Lean Render Views Replay

/-! ## What a computation's answer satisfies -/

/-- `x` satisfies `P`: whenever it answers, from any state, the answer has `P`. -/
def Satisfies {α : Type} (env : Env) (x : ReplayM α) (P : α → Prop) : Prop :=
  ∀ s b s', Replay.run env s x = (.ok b, s') → P b

theorem satisfies_pure {α : Type} (env : Env) {a : α} {P : α → Prop} (h : P a) : Satisfies env (pure a) P := by
  intro s b s' hr
  rw [run_pure] at hr
  cases hr
  exact h

theorem satisfies_of_returns {α : Type} (env : Env) {x : ReplayM α} {b : α} (h : Returns env x b) :
    Satisfies env x (· = b) := h

theorem satisfies_bind {α β : Type} (env : Env) {x : ReplayM α} {k : α → ReplayM β} {P : α → Prop} {Q : β → Prop}
    (hx : Satisfies env x P) (hk : ∀ a, P a → Satisfies env (k a) Q) : Satisfies env (x >>= k) Q := by
  intro s c s' h
  rw [run_bind] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a => exact hk a (hx s a s₁ hr) s₁ c s' h
  | error e => cases h

theorem satisfies_map {α β : Type} (env : Env) {x : ReplayM α} {P : α → Prop} {Q : β → Prop} (f : α → β)
    (hx : Satisfies env x P) (hf : ∀ a, P a → Q (f a)) : Satisfies env (f <$> x) Q := by
  intro s c s' h
  rw [run_map] at h
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | ok a =>
    cases h
    exact hf a (hx _ _ _ hr)
  | error e => cases h

theorem satisfies_ite {α : Type} (env : Env) (p : Prop) [Decidable p] {x y : ReplayM α} {P : α → Prop}
    (hx : Satisfies env x P) (hy : Satisfies env y P) : Satisfies env (if p then x else y) P := by
  split <;> assumption

/-- A conditional of the renderer, run in a context. -/
theorem satisfies_run_ite {α : Type} (env : Env) (c : Ctx ReplayM) (p : Prop) [Decidable p]
    {x y : RenderIn ReplayM α} {P : α → Prop} (hx : Satisfies env (x.run c) P) (hy : Satisfies env (y.run c) P) :
    Satisfies env ((if p then x else y).run c) P := by
  split <;> assumption

theorem satisfies_isolated {α : Type} (env : Env) {x : ReplayM α} {P : α → Prop} (hx : Satisfies env x P) :
    Satisfies env (Replay.isolated x) P := by
  intro s b s' h
  rw [run_isolated] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rcases hr : Replay.run env (initial env) x with ⟨r, s₁⟩
  rw [hr] at h1
  cases r with
  | ok a =>
    cases h1
    exact hx _ _ _ hr
  | error e => cases h1

/-- Running a framed computation: the computation itself, its answer, and
the problems before it, then what it added. This is `framed`'s definition. -/
theorem run_framed {α : Type} (env : Env) (s : State) (x : ReplayM α) :
    Replay.run env s (Replay.framed x) =
      ((Replay.run env s x).1,
       { (Replay.run env s x).2 with logs.problems :=
           s.logs.problems ++ (Replay.run env s x).2.logs.problems.extract s.logs.problems.size }) := rfl

theorem run_renderIn_framed {α : Type} (c : Ctx ReplayM) (x : RenderIn ReplayM α) :
    (Host.framed x).run c = Replay.framed (x.run c) := rfl

theorem satisfies_framed {α : Type} (env : Env) {x : ReplayM α} {P : α → Prop} (hx : Satisfies env x P) :
    Satisfies env (Replay.framed x) P := by
  intro s b s' h
  rw [run_framed] at h
  have h1 := congrArg Prod.fst h
  simp only at h1
  rcases hr : Replay.run env s x with ⟨r, s₁⟩
  rw [hr] at h1
  cases r with
  | ok a =>
    cases h1
    exact hx _ _ _ hr
  | error e => cases h1

/-- Any answer of a computation of `Unit` is `()`. -/
theorem satisfies_true {α : Type} (env : Env) (x : ReplayM α) : Satisfies env x fun _ => True :=
  fun _ _ _ _ => trivial

/-- Weakening. -/
theorem Satisfies.mono {α : Type} {env : Env} {x : ReplayM α} {P Q : α → Prop} (hx : Satisfies env x P)
    (h : ∀ a, P a → Q a) : Satisfies env x Q :=
  fun s b s' hr => h b (hx s b s' hr)

/-- Running a `try … catch`: the computation, or on failure the handler
from the state it left. -/
theorem run_tryCatch {α : Type} (env : Env) (s : State) (x : ReplayM α) (h : String → ReplayM α) :
    Replay.run env s (tryCatch x h) =
      match Replay.run env s x with
      | (.ok a, s') => (.ok a, s')
      | (.error e, s') => Replay.run env s' (h e) := by
  rcases hr : Replay.run env s x with ⟨r, s'⟩
  simp only [Replay.run, ReaderT.run, ExceptT.run] at hr ⊢
  change StateT.run (ExceptT.tryCatch (x env) fun e => h e env) s = _
  cases r <;> simp [ExceptT.tryCatch, ExceptT.mk, StateT.run_bind, hr] <;> rfl

theorem satisfies_tryCatch {α : Type} (env : Env) {x : ReplayM α} {h : String → ReplayM α} {P : α → Prop}
    (hx : Satisfies env x P) (hh : ∀ e, Satisfies env (h e) P) : Satisfies env (tryCatch x h) P := by
  intro s b s' hr
  rw [run_tryCatch] at hr
  rcases hx' : Replay.run env s x with ⟨r, s₁⟩
  rw [hx'] at hr
  cases r with
  | ok a =>
    cases hr
    exact hx _ _ _ hx'
  | error e => exact hh e _ _ _ hr

/-- A failure answers nothing. -/
theorem satisfies_throw {α : Type} (env : Env) (e : String) (P : α → Prop) :
    Satisfies env (throw e : ReplayM α) P := by
  intro s b s' h
  cases h

/-- Opening a local in the pure host: the continuation's answer. -/
theorem satisfies_withLocal {α : Type} (env : Env) (n : Name) (bi : BinderInfo) (t : Expr)
    {k : Expr → ReplayM α} {P : α → Prop} (hk : ∀ x, Satisfies env (k x) P) :
    Satisfies env (Replay.withLocal n bi t k) P := by
  unfold Replay.withLocal
  refine satisfies_bind env (satisfies_true env _) fun f _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun saved _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun _ _ => ?_
  refine satisfies_bind env (P := fun r : Except String α => ∀ a, r = .ok a → P a)
    (satisfies_tryCatch env (satisfies_map env _ (hk _) fun a ha b hb => by cases hb; exact ha)
      fun e => satisfies_pure env fun a h => by cases h) fun r hr => ?_
  refine satisfies_bind env (satisfies_true env _) fun _ _ => ?_
  cases r with
  | ok a => exact satisfies_pure env (hr a rfl)
  | error e => exact satisfies_throw env e P


/-! ## What a reading records of its run -/

/-- The notation's productions in a context: those of the grammar it
validates in (`Entry.validatingCtx` and `ReplayRun.runView` set it to the
notation grammar of the rules in scope), or of that grammar. -/
def baseProds (c : Ctx ReplayM) : Array Validate.Prod :=
  (c.grammar.getD (Validate.notationGrammar c.rules c.variant c.callVars c.subscriptVars c.casesMatch
    c.listLiterals)).prods.map (·.1)

/-- What `readFormula` records holds of the text it read: the text is the
document's; the readings and flags are the shared parser's, on the text's
tokens, in the formula's grammar, at its sort; and the formula's grammar is
the notation's productions pruned to the text's tokens, with the atoms
(`Validate.formulaGrammar`). -/
def ReadInv (c : Ctx ReplayM) (d : Layout.Doc) (r : Read) : Prop :=
  r.tex = d.render 100000 ∧
    (r.rs, r.flags) = Validate.readBackWith Validate.algebra r.g (Validate.tokenize r.tex) r.sort ∧
    r.g = Validate.formulaGrammar (baseProds c) (Render.leaves r.atoms) (Validate.tokenize r.tex)

/-- The invariant depends on the context only through the notation's
productions. -/
theorem ReadInv.congr {c c' : Ctx ReplayM} (h : baseProds c' = baseProds c) {d : Layout.Doc} {r : Read}
    (hr : ReadInv c' d r) : ReadInv c d r := by
  unfold ReadInv at hr ⊢
  rw [h] at hr
  exact hr

theorem readFormula_inv (env : Env) (c : Ctx ReplayM) (e : Expr) (d : Layout.Doc) (atoms : Array Atom) (retry : Bool) :
    Satisfies env ((readFormula e d atoms retry).run c) fun p => ReadInv c d p.1 := by
  unfold readFormula
  simp only [ReaderT.run_bind, run_read, pure_bind]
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
  refine satisfies_bind env (satisfies_true env _) fun res _ => ?_
  cases res with
  | error msg =>
    refine satisfies_run_ite env _ _ ?_ (satisfies_pure env hinv)
    simp only [ReaderT.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun _ _ => satisfies_pure env hinv
  | ok et =>
    rcases et with ⟨e', typed⟩
    refine satisfies_bind env (satisfies_true env _) fun free _ => ?_
    exact satisfies_bind env (satisfies_true env _) fun judged _ => satisfies_pure env hinv

theorem validate_inv (env : Env) (c : Ctx ReplayM) (e : Expr) (d : Layout.Doc) (atoms : Array Atom)
    (problems : Cell ReplayM (Array String)) (renderMs : Nat) (retry : Bool) :
    Satisfies env ((validate e d atoms problems renderMs retry).run c) fun p => ReadInv c d p.2 := by
  unfold validate
  simp only [ReaderT.run_bind, run_renderIn_framed]
  refine satisfies_bind env (satisfies_framed env (readFormula_inv env c e d atoms retry)) fun ⟨rd, f⟩ hrd => ?_
  exact satisfies_bind env (satisfies_true env _) fun v _ => satisfies_pure env hrd

theorem levels_inv (env : Env) (c : Ctx ReplayM) (e : Expr) (problems : Cell ReplayM (Array String))
    (renderAt : Nat → RenderIn ReplayM (Layout.Doc × Array Atom)) (first : Layout.Doc × Array Atom × Nat) :
    ∀ (left level : Nat) (d : Layout.Doc) (atoms : Array Atom) (renderMs : Nat) (v : Render.Verdict)
      (r : Read) (best : Option (Layout.Doc × Array Atom × Nat)), ReadInv c d r →
      Satisfies env ((checked.levels e problems renderAt first left level d atoms renderMs v r best).run c)
        fun p => ReadInv c p.1 p.2
  | 0, level, d, atoms, renderMs, v, r, best, hr => by
    unfold checked.levels
    refine satisfies_run_ite env _ _ (satisfies_pure env hr) ?_
    rcases hb : (if v == .open && best.isNone then some (d, atoms, renderMs) else best).getD first with ⟨db, ab, mb⟩
    simp only [hb, ReaderT.run_bind]
    exact satisfies_bind env (validate_inv env c e db ab problems mb false) fun p hp => satisfies_pure env hp
  | left + 1, level, d, atoms, renderMs, v, r, best, hr => by
    unfold checked.levels
    refine satisfies_run_ite env _ _ (satisfies_pure env hr) ?_
    simp only [ReaderT.run_bind]
    refine satisfies_bind env (satisfies_true env _) fun t1 _ => ?_
    refine satisfies_bind env (satisfies_true env _) fun ⟨d', atoms'⟩ _ => ?_
    refine satisfies_bind env (satisfies_true env _) fun now _ => ?_
    refine satisfies_run_ite env _ _ (levels_inv env c e problems renderAt first left _ d atoms renderMs v r _ hr) ?_
    simp only [ReaderT.run_bind, run_withReader]
    refine satisfies_bind env (validate_inv env _ e d' atoms' problems _ true) fun ⟨v', r'⟩ hr' => ?_
    exact levels_inv env c e problems renderAt first left _ d' atoms' _ v' r' _ (ReadInv.congr rfl hr')

theorem checked_inv (env : Env) (c : Ctx ReplayM) (e : Expr) (problems : Cell ReplayM (Array String))
    (renderAt : Nat → RenderIn ReplayM (Layout.Doc × Array Atom)) :
    Satisfies env ((checked e problems renderAt).run c) fun p => ReadInv c p.1 p.2 := by
  unfold checked
  simp only [ReaderT.run_bind, run_read, pure_bind]
  refine satisfies_bind env (satisfies_true env _) fun t0 _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun ⟨d₀, atoms₀⟩ _ => ?_
  refine satisfies_bind env (satisfies_true env _) fun now _ => ?_
  refine satisfies_bind env (validate_inv env c e d₀ atoms₀ problems _ _) fun ⟨v, r⟩ hr => ?_
  exact levels_inv env c e problems renderAt _ _ _ d₀ atoms₀ _ v r none hr

theorem renderTop_inv (env : Env) (c : Ctx ReplayM) (e : Expr) :
    Satisfies env ((renderTop e).run c) fun p => ∀ r, p.2 = some r → ReadInv c p.1 r := by
  unfold renderTop
  simp only [ReaderT.run_bind, run_read, pure_bind]
  cases hp : c.problems with
  | none =>
    simp only [ReaderT.run_bind]
    exact satisfies_bind env (satisfies_true env _) fun d _ => satisfies_pure env fun r h => by cases h
  | some problems =>
    cases ha : c.atoms with
    | some atoms =>
      simp only [ReaderT.run_bind]
      exact satisfies_bind env (satisfies_true env _) fun d _ => satisfies_pure env fun r h => by cases h
    | none =>
      simp only [ReaderT.run_bind]
      refine satisfies_bind env (checked_inv env c e problems _) fun ⟨d, r⟩ hr => ?_
      exact satisfies_pure env fun r' h => by cases h; exact hr

/-- Opening a binder keeps the notation's productions of the context. -/
theorem withBinder_inv {α : Type} (env : Env) (c₀ c : Ctx ReplayM) (hc : baseProds c = baseProds c₀) (n : Name)
    (bi : BinderInfo) (t : Expr) {k : Expr → RenderIn ReplayM α} {P : α → Prop}
    (hk : ∀ x c', baseProds c' = baseProds c₀ → Satisfies env ((k x).run c') P) :
    Satisfies env ((withBinder n bi t k).run c) P := by
  show Satisfies env (Replay.withLocal n bi t fun x => (k x).run { c with scope := c.scope.push (x.fvarId!, n, t) }) P
  exact satisfies_withLocal env n bi t fun x => hk x _ hc

theorem withPart_go_inv {α : Type} (env : Env) (c₀ : Ctx ReplayM) (p : Part) {k : Expr → RenderIn ReplayM α}
    {P : α → Prop} (hk : ∀ x c', baseProds c' = baseProds c₀ → Satisfies env ((k x).run c') P) :
    ∀ (n : Nat) (i : Nat) (xs : Array Expr) (c : Ctx ReplayM), baseProds c = baseProds c₀ → p.scope.size - i ≤ n →
      Satisfies env ((withPart.go p k i xs).run c) P := by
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
theorem withPart_inv {α : Type} (env : Env) (c : Ctx ReplayM) (p : Part) {k : Expr → RenderIn ReplayM α} {P : α → Prop}
    (hk : ∀ x c', baseProds c' = baseProds c → Satisfies env ((k x).run c') P) : Satisfies env ((withPart p k).run c) P :=
  withPart_go_inv env c p hk _ 0 #[] c rfl (Nat.le_refl _)

/-- What a part's printing records of its text holds of it, for the
record's context. -/
theorem printRead_inv (R : Record) (q : Part) {d : Layout.Doc} {r : Read}
    (h : eval R (printRead q) = .ok (d, some r)) : ReadInv R.ctx d r := by
  unfold eval printRead at h
  rw [run_renderIn_isolated] at h
  have hs := satisfies_isolated R.env (withPart_inv R.env R.ctx q fun x c' hc' =>
    (renderTop_inv R.env c' x).mono fun p hp r hr => ReadInv.congr hc' (hp r hr))
  rcases hr : Replay.run R.env (initial R.env) (Replay.isolated ((withPart q renderTop).run R.ctx)) with ⟨res, s'⟩
  rw [hr] at h
  simp only at h
  subst h
  exact hs _ _ _ hr r rfl

/-! ## The validator the record gives, and the decision's soundness -/

/-- What a part's printing read back: of the final text, when the print
succeeded under validation. -/
def readOf (R : Record) (q : Part) : Option Read :=
  match eval R (printRead q) with
  | .ok (_, r) => r
  | .error _ => none

/-- The validator the record gives: Lean's sorts; of each part, the grammar
and the sort its text was read in, and a reading judged well typed, or
agreeing with the part, when the extractor judged it so (`Read.judged`). -/
def Validator.ofRecord (R : Record) : SpliceModel.Validator Part :=
  { A := Validate.algebra,
    grammar := fun q => ((readOf R q).map (·.g)).getD default,
    sort := fun q => ((readOf R q).map (·.sort)).getD "",
    typed := fun q rd => (readOf R q).any fun r => r.judged.any fun j => j.reading == rd && j.typed,
    denotes := fun q rd => (readOf R q).any fun r => r.judged.any fun j => j.reading == rd && j.agrees }

/-- The validator the record gives at each view: the record's, in the
view's context. -/
def Validator.ofRules (R : Record) : View → SpliceModel.Validator Part := fun v => Validator.ofRecord (R.view v)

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
theorem eval_map {α β : Type} (R : Record) (f : α → β) (x : RenderIn ReplayM α) :
    eval R (f <$> x) = (eval R x).map f := by
  unfold eval
  simp only [ReaderT.run_map, run_map]
  rcases h : Replay.run R.env (initial R.env) (x.run R.ctx) with ⟨res, s'⟩
  cases res <;> rfl

/-- The notation prints a part as the document its printing returned. -/
theorem print_eq (R : Record) (q : Part) {d : Layout.Doc} {r : Option Read}
    (h : eval R (printRead q) = .ok (d, r)) : print R q = d := by
  unfold print printPart
  rw [eval_map, h]
  rfl

/-- **A formula the extractor validates, the record's validator accepts.**
When a part's printing succeeds under validation and the decision on what
was read back is `done` with no problem, the validator the record gives
accepts the text printed as the part: in the text's grammar at its sort,
exactly one reading is well typed, that reading denotes the part, and the
parser raised no flag. -/
theorem accepts_of_decide (R : Record) (q : Part) {d : Layout.Doc} {r : Read}
    (h : eval R (printRead q) = .ok (d, some r))
    (hd : (Render.decide r).verdict = .done) (hp : (Render.decide r).problem = none) :
    (Validator.ofRecord R).Accepts ((Notation.ofRecord R (Validator.ofRecord R)).text q) q := by
  obtain ⟨htex, hrb, -⟩ := printRead_inv R q h
  obtain ⟨rd, h1, h2, h3⟩ := decide_accepts r hd hp
  have hro : readOf R q = some r := by unfold readOf; rw [h]
  have htext : (Notation.ofRecord R (Validator.ofRecord R)).text q = (d.render 100000).toList := by
    simp only [SpliceModel.Notation.text, Notation.ofRecord, print_eq R q h]
  rw [htext]
  unfold SpliceModel.Validator.Accepts SpliceModel.Validator.tokens
  rw [String.ofList_toList, ← htex]
  simp only [Validator.ofRecord, hro, Option.map_some, Option.getD_some, Option.any_some]
  rw [← hrb]
  exact ⟨rd, h1, h2, h3⟩

/-! ## The notation's grammar with the atoms

The record's validator reads a part's formula in the formula's grammar
(`Validate.formulaGrammar`): the notation's productions whose tokens all
occur in it, and its atoms. `SpliceModel.GrammarPruning` shows a reading in
the notation's grammar with the atoms is one in the formula's, so a formula
the record's validator accepts reads back as its part in the unpruned
grammar (`readsPart_unpruned`), for a notation whose productions are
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
def unprunedGrammar (R : Record) (q : Part) : Validate.Grammar :=
  Validate.Grammar.of (baseProds R.ctx ++ Render.leaves (((readOf R q).map (·.atoms)).getD #[]))

/-- The record's validator, reading in the unpruned grammar. -/
def Validator.unpruned (R : Record) : SpliceModel.Validator Part :=
  { Validator.ofRecord R with grammar := unprunedGrammar R }

/-- The unpruned grammar is the context's notation grammar extended with
the atoms, when the context validates in a grammar of productions (as
`notationGrammar` is). -/
theorem unprunedGrammar_eq_extend (R : Record) (q : Part) (qs : Array Validate.Prod)
    (h : R.ctx.grammar = some (Validate.Grammar.of qs)) :
    unprunedGrammar R q = (Validate.Grammar.of qs).extend (Render.leaves (((readOf R q).map (·.atoms)).getD #[])) := by
  unfold unprunedGrammar baseProds
  rw [h, Option.getD_some, SpliceModel.of_prods_fst, SpliceModel.of_append]

/-- **A formula the record's validator accepts reads back as its part in
the notation's grammar with the atoms.** -/
theorem readsPart_unpruned (R : Record) (q : Part) (hpr : Prunable (baseProds R.ctx))
    (h : (Validator.ofRecord R).Accepts ((Notation.ofRecord R (Validator.ofRecord R)).text q) q) :
    (Validator.unpruned R).ReadsPart ((Notation.ofRecord R (Validator.ofRecord R)).text q) q := by
  cases hro : readOf R q with
  | none =>
    exfalso
    obtain ⟨rd, h1, -, -⟩ := h
    have hf : ∀ l : List Validate.Reading, l.filter (fun _ => false) = [] := fun l => by
      induction l <;> simp [*]
    simp [Validator.ofRecord, hro, hf] at h1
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
    have htext : (Notation.ofRecord R (Validator.ofRecord R)).text q = (d.render 100000).toList := by
      simp only [SpliceModel.Notation.text, Notation.ofRecord, print_eq R q he]
    have htoks : SpliceModel.Validator.tokens ((Notation.ofRecord R (Validator.ofRecord R)).text q) =
        Validate.tokenize r.tex := by
      rw [htext]
      unfold SpliceModel.Validator.tokens
      rw [String.ofList_toList, ← htex]
    have hg' : (Validator.ofRecord R).grammar q = Validate.formulaGrammar (baseProds R.ctx) (Render.leaves r.atoms)
        (SpliceModel.Validator.tokens ((Notation.ofRecord R (Validator.ofRecord R)).text q)) := by
      rw [htoks]
      simp only [Validator.ofRecord, hro, Option.map_some, Option.getD_some]
      exact hg
    have hu : unprunedGrammar R q = Validate.Grammar.of (baseProds R.ctx ++ Render.leaves r.atoms) := by
      simp [unprunedGrammar, hro]
    intro rd σ hexp hty
    show _ = true
    refine SpliceModel.Validator.accepts_readsPart_unpruned (Validator.ofRecord R) (baseProds R.ctx)
      (Render.leaves r.atoms) hg' (fun p hp => (hpr p hp).1) (fun p hp hc => ?_) h rd σ ?_ hty
    · obtain ⟨s, pr, hs⟩ := (hpr p hp).2 hc
      exact present_of_hole hs
    · have hexp' : SpliceModel.Exp (Validator.ofRecord R).A (unprunedGrammar R q)
          (SpliceModel.Validator.tokens ((Notation.ofRecord R (Validator.ofRecord R)).text q))
          ((Validator.ofRecord R).sort q) 0 none (unprunedGrammar R q).chain0 0
          (SpliceModel.Validator.tokens ((Notation.ofRecord R (Validator.ofRecord R)).text q)).size rd σ := hexp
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
theorem prunable_baseProds (c : Ctx ReplayM)
    (h : c.grammar = none ∨ c.grammar = some (Validate.notationGrammar c.rules c.variant c.callVars c.subscriptVars
      c.casesMatch c.listLiterals)) : Prunable (baseProds c) := by
  unfold baseProds
  rcases h with h | h <;> rw [h]
  · exact prunable_notationGrammar _ _ _ _ _ _
  · exact prunable_notationGrammar _ _ _ _ _ _

/-- `readsPart_unpruned` for a record whose context validates in the
notation grammar of its rules, as the replay's does. -/
theorem readsPart_unpruned_of_ctx (R : Record) (q : Part)
    (hc : R.ctx.grammar = none ∨ R.ctx.grammar = some (Validate.notationGrammar R.ctx.rules R.ctx.variant
      R.ctx.callVars R.ctx.subscriptVars R.ctx.casesMatch R.ctx.listLiterals))
    (h : (Validator.ofRecord R).Accepts ((Notation.ofRecord R (Validator.ofRecord R)).text q) q) :
    (Validator.unpruned R).ReadsPart ((Notation.ofRecord R (Validator.ofRecord R)).text q) q :=
  readsPart_unpruned R q (prunable_baseProds R.ctx hc) h

/-- `readsPart_unpruned` at a view: the view's context validates in the
notation grammar of its rules at the view's variant, by construction. -/
theorem readsPart_unpruned_view (R : Record) (v : View) (q : Part)
    (h : (Validator.ofRules R v).Accepts ((Notation.ofRules R (Validator.ofRules R) v).text q) q) :
    (Validator.unpruned (R.view v)).ReadsPart ((Notation.ofRules R (Validator.ofRules R) v).text q) q :=
  readsPart_unpruned_of_ctx (R.view v) q (Or.inr rfl) h

end Imprimatur.Model
