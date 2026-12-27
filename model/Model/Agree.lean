/-
Copyright (c) 2026 The imprimatur authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Model.Verify

/-!
# A host that agrees with the transcript prints what the replay printed

The replay answers a view's questions from the transcript a bundle holds
(`Imprimatur.Replay`). This module says what a replay that succeeds shows
of any other host (docs/verified-extraction.md, phase J, step 10). A host
is taken as a table of answers by question, as the transcript is one: the
transcript with other judgements (`hostOf`). It *agrees* with the transcript when
it answers every question the transcript answers, the same (`Agrees`); it may
answer more. Then a program whose replay missed no question runs over the
host as it ran over the transcript: the same answer and the same state at the
end, so the same questions asked and the same things logged
(`run_agrees`). A replay that missed nothing found every answer it asked
for, so agreement on the transcript is enough. For a view the verifier
accepted, the host prints the bundle's text (`viewOk_agrees`).

No model of Lean is needed: the theorem is of every table. That Lean's
answers, written as the transcript writes them, are such a table is what the
audit's check of the transcript computes, and is not proved.

`Model.viewReplays_of_export` is the like statement of the raw transcript, the
terms as the export had them in memory (`Runs.mono` over `RawExt`); this
one is of the judgements a file holds.
-/

namespace Imprimatur.Model

open Lean Render Views Replay Prog

/-- A host, as a table of answers: the transcript with other judgements, its
table of terms and its own world as they are. -/
abbrev hostOf (E : Env) (J : Std.HashMap String Judgement) : Env := { E with judgements := J }

/-- A table of answers agrees with the transcript: every question the transcript
answers, it answers the same. -/
def Agrees (E : Env) (J : Std.HashMap String Judgement) : Prop :=
  ∀ (k : String) (g : Judgement), E.judgements[k]? = some g → J[k]? = some g

/-- A transcript agrees with itself. -/
theorem Agrees.refl (E : Env) : Agrees E E.judgements := fun _ _ h => h

/-- No raw judgement is in an empty table. -/
theorem find?_empty (k : RawKey) : RawTable.find? {} k = none := by
  simp [RawTable.find?]

/-- The transcript a file gives holds no raw judgement. -/
theorem envOf_raw (terms : Array Node) (judgements : Array Judgement) (k : RawKey) :
    (Replay.envOf terms judgements).raw.find? k = none :=
  find?_empty k

/-! ## The questions missed only grow -/

/-- Appending, each entry once, does not shrink. -/
theorem size_le_appendOnce (a b : Array String) : a.size ≤ (appendOnce a b).size := by
  unfold appendOnce
  rw [← Array.foldl_toList]
  generalize b.toList = l
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    split <;> simp

/-- What is appended to, when nothing results, was nothing and had nothing
appended. -/
theorem appendOnce_eq_empty {a b : Array String} (h : appendOnce a b = #[]) : a = #[] ∧ b = #[] := by
  have ha : a = #[] := by
    have := size_le_appendOnce a b
    rw [h] at this
    exact Array.eq_empty_of_size_eq_zero (Nat.le_zero.mp this)
  subst ha
  refine ⟨rfl, ?_⟩
  rcases b with ⟨l⟩
  cases l with
  | nil => rfl
  | cons x l =>
    exfalso
    have h1 : ((#[] : Array String).push x).size ≤ (appendOnce (#[] : Array String) ⟨x :: l⟩).size := by
      have := size_le_appendOnce ((#[] : Array String).push x) ⟨l⟩
      unfold appendOnce at this ⊢
      rw [← Array.foldl_toList] at this ⊢
      simpa using this
    rw [h] at h1
    simp at h1

/-! ## The simulation -/

section

variable (E : Env) (J : Std.HashMap String Judgement)

/-- A computation runs over the host as over the transcript, when its run over
the transcript missed no question: then none was missed before it either, and
the host's run answers the same and ends in the same state. -/
def Same {β : Type} (x : ReplayM β) : Prop :=
  ∀ s out s', Replay.run E s x = (out, s') → s'.logs.missing = #[] →
    s.logs.missing = #[] ∧ Replay.run (hostOf E J) s x = (out, s')

/-- What a computation answers over the transcript, when it answers, has a
property. -/
def Good {β : Type} (P : β → Prop) (x : ReplayM β) : Prop :=
  ∀ s b s', Replay.run E s x = (.ok b, s') → P b

/-- What a program at a depth leaves is good: at depth 0 an answer, of
which nothing is asked; further in, the computation to run once the scope
is left, which runs over the host as over the transcript and leaves what is
good. -/
def Post {α : Type} : (n : Nat) → Rest ReplayM n α → Prop
  | 0, _ => True
  | n + 1, c => Same E J (β := Rest ReplayM n α) c ∧ Good E (Post n) (β := Rest ReplayM n α) c

variable {E J}

theorem same_pure {β : Type} (b : β) : Same E J (pure b : ReplayM β) := by
  intro s out s' h hm
  rw [run_pure] at h
  cases h
  exact ⟨hm, rfl⟩

theorem good_pure {β : Type} {P : β → Prop} {b : β} (h : P b) : Good E P (pure b : ReplayM β) := by
  intro s b' s' hr
  rw [run_pure] at hr
  cases hr
  exact h

theorem same_throw {β : Type} (e : String) : Same E J (throw e : ReplayM β) := by
  intro s out s' h hm
  cases h
  exact ⟨hm, rfl⟩

theorem good_throw {β : Type} (P : β → Prop) (e : String) : Good E P (throw e : ReplayM β) := by
  intro s b s' h
  cases h

/-- A bind runs the same when its parts do. -/
theorem same_bind {β γ : Type} {P : β → Prop} {x : ReplayM β} {k : β → ReplayM γ}
    (hx : Same E J x) (hg : Good E P x) (hk : ∀ b, P b → Same E J (k b)) : Same E J (x >>= k) := by
  intro s out s' h hm
  rw [run_bind] at h
  rcases hr : Replay.run E s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | error e =>
    cases h
    obtain ⟨h0, hh⟩ := hx s _ _ hr hm
    refine ⟨h0, ?_⟩
    rw [run_bind, hh]
  | ok b =>
    obtain ⟨h1, hh1⟩ := hk b (hg s b s₁ hr) s₁ out s' h hm
    obtain ⟨h0, hh⟩ := hx s _ _ hr h1
    refine ⟨h0, ?_⟩
    rw [run_bind, hh]
    exact hh1

/-- What a bind answers is good when what its second part answers is. -/
theorem good_bind {β γ : Type} {P : β → Prop} {Q : γ → Prop} {x : ReplayM β} {k : β → ReplayM γ}
    (hg : Good E P x) (hk : ∀ b, P b → Good E Q (k b)) : Good E Q (x >>= k) := by
  intro s c s' h
  rw [run_bind] at h
  rcases hr : Replay.run E s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | error e => cases h
  | ok b => exact hk b (hg s b s₁ hr) s₁ c s' h

/-- An isolated computation runs the same when it does: the transcript's own
world is the host's, and the questions missed are appended. -/
theorem same_isolated {β : Type} {x : ReplayM β} (hx : Same E J x) : Same E J (Replay.isolated x) := by
  intro s out s' h hm
  rw [run_isolated] at h
  rcases hr : Replay.run E (initial E) x with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  obtain ⟨h0, h1⟩ := appendOnce_eq_empty (a := s.logs.missing) (b := s₁.logs.missing) hm
  obtain ⟨-, hh⟩ := hx _ _ _ hr h1
  refine ⟨h0, ?_⟩
  have hi : initial (hostOf E J) = initial E := rfl
  rw [run_isolated, hi, hh]

theorem good_isolated {β : Type} {P : β → Prop} {x : ReplayM β} (hx : Good E P x) :
    Good E P (Replay.isolated x) := by
  intro s b s' h
  rw [run_isolated] at h
  rcases hr : Replay.run E (initial E) x with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  exact hx _ _ _ hr

/-- A framed computation runs the same when it does. -/
theorem same_framed {β : Type} {x : ReplayM β} (hx : Same E J x) : Same E J (Replay.framed x) := by
  intro s out s' h hm
  rw [run_framed] at h
  rcases hr : Replay.run E s x with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  obtain ⟨h0, hh⟩ := hx _ _ _ hr hm
  refine ⟨h0, ?_⟩
  rw [run_framed, hh]

theorem good_framed {β : Type} {P : β → Prop} {x : ReplayM β} (hx : Good E P x) :
    Good E P (Replay.framed x) := by
  intro s b s' h
  rw [run_framed] at h
  rcases hr : Replay.run E s x with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  exact hx _ _ _ hr

/-- A computation under a local runs the same when it does. -/
theorem same_withLocal {β : Type} (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → ReplayM β}
    (hk : ∀ v, Same E J (k v)) : Same E J (Replay.withLocal n bi t k) := by
  intro s out s' h hm
  rw [run_withLocal] at h
  rcases hr : Replay.run E (pushed s n bi t) (k (mkFVar (freshVar s))) with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  obtain ⟨h0, hh⟩ := hk _ _ _ _ hr hm
  refine ⟨h0, ?_⟩
  rw [run_withLocal, hh]

theorem good_withLocal {β : Type} {P : β → Prop} (n : Name) (bi : BinderInfo) (t : Expr) {k : Expr → ReplayM β}
    (hk : ∀ v, Good E P (k v)) : Good E P (Replay.withLocal n bi t k) := by
  intro s b s' h
  rw [run_withLocal] at h
  rcases hr : Replay.run E (pushed s n bi t) (k (mkFVar (freshVar s))) with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  exact hk _ _ _ _ hr

/-- A computation with locals renamed runs the same when it does. -/
theorem same_withRenamed {β : Type} (rs : Array (FVarId × Name)) {k : ReplayM β}
    (hk : Same E J k) : Same E J (Replay.withRenamed rs k) := by
  intro s out s' h hm
  rw [run_withRenamed] at h
  rcases hr : Replay.run E (renamed rs s) k with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  obtain ⟨h0, hh⟩ := hk _ _ _ hr hm
  refine ⟨h0, ?_⟩
  rw [run_withRenamed, hh]

theorem good_withRenamed {β : Type} {P : β → Prop} (rs : Array (FVarId × Name)) {k : ReplayM β}
    (hk : Good E P k) : Good E P (Replay.withRenamed rs k) := by
  intro s b s' h
  rw [run_withRenamed] at h
  rcases hr : Replay.run E (renamed rs s) k with ⟨r, s₁⟩
  rw [hr] at h
  cases h
  exact hk _ _ _ hr

/-- A `try … catch` runs the same when its parts do. -/
theorem same_tryCatch {β : Type} {x : ReplayM β} {h : String → ReplayM β}
    (hx : Same E J x) (hh : ∀ e, Same E J (h e)) : Same E J (tryCatch x h) := by
  intro s out s' hr hm
  rw [run_tryCatch] at hr
  rcases hrx : Replay.run E s x with ⟨r, s₁⟩
  rw [hrx] at hr
  cases r with
  | ok b =>
    cases hr
    obtain ⟨h0, hh'⟩ := hx s _ _ hrx hm
    refine ⟨h0, ?_⟩
    rw [run_tryCatch, hh']
  | error e =>
    obtain ⟨h1, hh1⟩ := hh e s₁ out s' hr hm
    obtain ⟨h0, hh'⟩ := hx s _ _ hrx h1
    refine ⟨h0, ?_⟩
    rw [run_tryCatch, hh']
    exact hh1

theorem good_tryCatch {β : Type} {P : β → Prop} {x : ReplayM β} {h : String → ReplayM β}
    (hx : Good E P x) (hh : ∀ e, Good E P (h e)) : Good E P (tryCatch x h) := by
  intro s b s' hr
  rw [run_tryCatch] at hr
  rcases hrx : Replay.run E s x with ⟨r, s₁⟩
  rw [hrx] at hr
  cases r with
  | ok b' =>
    cases hr
    exact hx s b _ hrx
  | error e => exact hh e s₁ b s' hr

theorem same_map {β γ : Type} (f : β → γ) {x : ReplayM β} (hx : Same E J x) : Same E J (f <$> x) := by
  intro s out s' h hm
  rw [run_map] at h
  rcases hr : Replay.run E s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r <;>
  · cases h
    obtain ⟨h0, hh⟩ := hx s _ _ hr hm
    refine ⟨h0, ?_⟩
    rw [run_map, hh]

theorem good_map {β γ : Type} {P : β → Prop} {Q : γ → Prop} (f : β → γ) {x : ReplayM β}
    (hx : Good E P x) (hf : ∀ b, P b → Q (f b)) : Good E Q (f <$> x) := by
  intro s c s' h
  rw [run_map] at h
  rcases hr : Replay.run E s x with ⟨r, s₁⟩
  rw [hr] at h
  cases r with
  | error e => cases h
  | ok b =>
    cases h
    exact hf b (hx s b _ hr)

/-! ## The operations -/

/-- An operation that asks nothing of the transcript reads no judgement. -/
theorem run_op_host (s : State) (q : Op) (hq : Op.asked q = none) :
    Replay.run (hostOf E J) s (Op.run q) = Replay.run E s (Op.run q) := by
  cases q <;> first | rfl | cases hq

/-- A computation on the world alone leaves the logs as they are
(`Replay.onWorld`'s definition). -/
theorem run_onWorld_logs {β : Type} (E : Env) (s : State) (x : WorldM β) :
    (Replay.run E s (onWorld x)).2.logs = s.logs := rfl

/-- Recording a formula misses no question. -/
theorem run_record_missing (s : State) (tex : String) (explicit : Nat) (verdict : String) (e e' : Expr)
    (den : Option Expr) (agreed : Bool) (skeleton : Option Expr) :
    (Replay.run E s (Host.record tex explicit verdict e e' den agreed skeleton : ReplayM _)).2.logs.missing =
      s.logs.missing := by
  simp only [Host.record, Replay.run_bind, Replay.run_modify, Replay.run_pure]
  have h := run_onWorld_logs E s (Record.formula tex explicit verdict e e' den agreed skeleton)
  rcases hr : Replay.run E s (onWorld (Record.formula tex explicit verdict e e' den agreed skeleton)) with ⟨r, s₁⟩
  rw [hr] at h
  simp only at h
  cases r <;> exact (congrArg Logs.missing h : s₁.logs.missing = s.logs.missing)

/-- An operation that asks nothing of the transcript misses no question. -/
theorem run_op_missing (s : State) (q : Op) (hq : Op.asked q = none) :
    (Replay.run E s (Op.run q)).2.logs.missing = s.logs.missing := by
  cases q
  case record => exact run_record_missing s _ _ _ _ _ _ _ _
  all_goals first | rfl | cases hq

/-- Spelling a question reads no judgement. -/
theorem run_question_host (s : State) (kind : String) (args : Array Expr) (texts : Array String) :
    Replay.run (hostOf E J) s (question kind args texts) = Replay.run E s (question kind args texts) := rfl

/-- A computation on the world alone, with its failure reworded, misses no
question. -/
theorem run_onWorld_missing {β : Type} (s : State) (x : WorldM β) (msg : String → String) :
    (Replay.run E s (tryCatch (onWorld x) fun e => Replay.fail (msg e))).2.logs.missing = s.logs.missing := by
  rw [run_tryCatch]
  have h : (Replay.run E s (onWorld x)).2.logs = s.logs := rfl
  rcases hr : Replay.run E s (onWorld x) with ⟨r, s₁⟩
  rw [hr] at h
  simp only at h
  cases r with
  | ok b => exact congrArg Logs.missing h
  | error e => exact congrArg Logs.missing h

/-- Spelling a question misses none. -/
theorem run_question_missing (s : State) (kind : String) (args : Array Expr) (texts : Array String) :
    (Replay.run E s (question kind args texts)).2.logs.missing = s.logs.missing := by
  unfold question
  exact run_onWorld_missing s _ _

/-- A decoding reads no judgement but through the table, and misses no
question: `Replay.decoding`'s definition. -/
theorem run_decoding {β : Type} (E : Env) (s : State) (x : ReplayM β) :
    Replay.run E s (decoding x) =
      ((Replay.run E.withoutJudgements s x).1,
       { (Replay.run E.withoutJudgements s x).2 with logs.missing := s.logs.missing }) := rfl

/-- **A question in the transcript is answered the same by a host that agrees.**
Over a transcript with no raw judgement, a question whose answer the transcript
holds is decoded with no other judgement in reach, and the host holds the
same answer; a question the transcript lacks is logged as missed. -/
theorem same_ask {β : Type} (hraw : ∀ k, E.raw.find? k = none) (hJ : Agrees E J) (kind : String)
    (args : Array Expr) (texts : Array String) (dec : Scope → Answer → ReplayM β) :
    Same E J (Replay.ask kind args texts dec) := by
  intro s out s' h hm
  have hraw' : ∀ k, (hostOf E J).raw.find? k = none := hraw
  have hunf : ∀ (E' : Env), (∀ k, E'.raw.find? k = none) →
      Replay.run E' s (Replay.ask kind args texts dec) =
        match Replay.run E' s (question kind args texts) with
        | (.ok a, s₁) =>
          match E'.judgements[a.1]? with
          | some g => Replay.run E' s₁ (decoding do dec (← answerScope g a.2) (.enc g.answer))
          | none => (.error s!"no judgement in the transcript for {kind} {texts}",
              { s₁ with logs.missing := appendOnce s₁.logs.missing #[a.1] })
        | (.error e, s₁) => (.error e, s₁) := by
    intro E' hr
    unfold Replay.ask
    simp only [Replay.run_bind, Replay.run_read, Replay.run_get, hr]
    rcases Replay.run E' s (question kind args texts) with ⟨r, s₁⟩
    cases r with
    | error e => rfl
    | ok a =>
      simp only
      cases E'.judgements[a.1]? <;> rfl
  rw [hunf E hraw] at h
  rw [hunf (hostOf E J) hraw', run_question_host]
  have hq := run_question_missing (E := E) s kind args texts
  rcases hr : Replay.run E s (question kind args texts) with ⟨r, s₁⟩
  rw [hr] at h hq
  simp only at hq
  cases r with
  | error e =>
    cases h
    exact ⟨hq ▸ hm, rfl⟩
  | ok kl =>
    obtain ⟨key, l⟩ := kl
    simp only at h ⊢
    cases hg : E.judgements[key]? with
    | none =>
      rw [hg] at h
      cases h
      exact absurd (appendOnce_eq_empty (a := s₁.logs.missing) (b := #[key]) hm).2 (by simp)
    | some g =>
      rw [hg] at h
      simp only [run_decoding] at h
      cases h
      have hm' : s₁.logs.missing = #[] := hm
      refine ⟨hq ▸ hm', ?_⟩
      rw [hJ key g hg]
      rfl

/-- **An operation runs over a host that agrees as over the transcript**, when
it missed no question. -/
theorem same_op (hraw : ∀ k, E.raw.find? k = none) (hJ : Agrees E J) (q : Op) :
    Same E J (Op.run q : ReplayM q.ans) := by
  cases hq : Op.asked q with
  | none =>
    intro s out s' h hm
    have hmiss := run_op_missing (E := E) s q hq
    rw [h] at hmiss
    exact ⟨hmiss ▸ hm, (run_op_host s q hq).trans h⟩
  | some a =>
    rw [op_run_asked q hq]
    exact same_ask hraw hJ _ _ _ _

/-! ## Programs -/

/-- **A program runs over a host that agrees as over the transcript**, node by
node: its run over the transcript, when it missed no question, is its run over
the host, and what it leaves at a scope's end is a computation of which
the same holds. -/
theorem same_run (hraw : ∀ k, E.raw.find? k = none) (hJ : Agrees E J) {α : Type} :
    ∀ {n : Nat} (p : Tree α n),
      Same E J (Prog.run p : ReplayM (Rest ReplayM n α)) ∧ Good E (Post E J n) (Prog.run p : ReplayM (Rest ReplayM n α))
  | _, .done a => ⟨same_pure a, good_pure trivial⟩
  | _, .exit r => ⟨same_pure _, good_pure (same_run hraw hJ r)⟩
  | _, .op q c =>
    ⟨same_bind (P := fun _ => True) (same_op hraw hJ q) (fun _ _ _ _ => trivial) fun b _ => (same_run hraw hJ (c b)).1,
     good_bind (P := fun _ => True) (fun _ _ _ _ => trivial) fun b _ => (same_run hraw hJ (c b)).2⟩
  | _, .fail e => ⟨same_throw e, good_throw _ e⟩
  | _, .isolated b =>
    have ih := same_run hraw hJ b
    ⟨same_bind (same_isolated ih.1) (good_isolated ih.2) fun _ hc => hc.1,
     good_bind (good_isolated ih.2) fun _ hc => hc.2⟩
  | _, .framed b =>
    have ih := same_run hraw hJ b
    ⟨same_bind (same_framed ih.1) (good_framed ih.2) fun _ hc => hc.1,
     good_bind (good_framed ih.2) fun _ hc => hc.2⟩
  | _, .withLocal x bi t b =>
    ⟨same_bind (same_withLocal x bi t fun v => (same_run hraw hJ (b v)).1)
        (good_withLocal x bi t fun v => (same_run hraw hJ (b v)).2) fun _ hc => hc.1,
     good_bind (good_withLocal x bi t fun v => (same_run hraw hJ (b v)).2) fun _ hc => hc.2⟩
  | _, .withRenamed rs b =>
    have ih := same_run hraw hJ b
    ⟨same_bind (same_withRenamed rs ih.1) (good_withRenamed rs ih.2) fun _ hc => hc.1,
     good_bind (good_withRenamed rs ih.2) fun _ hc => hc.2⟩
  | n, .attempt b h => by
    have ih := same_run hraw hJ b
    have ihh := same_run hraw hJ h
    have hs : Same E J (Host.attempt (Prog.run b) : ReplayM (Option (ReplayM (Rest ReplayM n α)))) :=
      same_tryCatch (same_map _ ih.1) fun _ => same_pure _
    have hg : Good E (fun o => ∀ c, o = some c → Post E J (n + 1) c)
        (Host.attempt (Prog.run b) : ReplayM (Option (ReplayM (Rest ReplayM n α)))) :=
      good_tryCatch (good_map _ ih.2 fun c hc c' h' => by cases h'; exact hc)
        fun _ => good_pure fun c h' => by cases h'
    rw [Prog.run_attempt']
    refine ⟨same_bind hs hg fun o ho => ?_, good_bind hg fun o ho => ?_⟩
    · cases o with
      | none => exact ihh.1
      | some c => exact (ho c rfl).1
    · cases o with
      | none => exact ihh.2
      | some c => exact (ho c rfl).2
  | n, .guard b h => by
    have ih := same_run hraw hJ b
    have hs : Same E J (Host.guard (Prog.run b) : ReplayM (Except String (ReplayM (Rest ReplayM n α)))) :=
      same_tryCatch (same_map _ ih.1) fun e =>
        same_bind (P := fun _ => True) (fun s out s' hr hm => by cases hr; exact ⟨hm, rfl⟩)
          (fun _ _ _ _ => trivial) fun _ _ => same_pure _
    have hg : Good E (fun o => ∀ c, o = .ok c → Post E J (n + 1) c)
        (Host.guard (Prog.run b) : ReplayM (Except String (ReplayM (Rest ReplayM n α)))) :=
      good_tryCatch (good_map _ ih.2 fun c hc c' h' => by cases h'; exact hc)
        fun e => good_bind (P := fun _ => True) (fun _ _ _ _ => trivial) fun _ _ => good_pure fun c h' => by cases h'
    rw [Prog.run_guard']
    refine ⟨same_bind hs hg fun o ho => ?_, good_bind hg fun o ho => ?_⟩
    · cases o with
      | error e => exact (same_run hraw hJ (h e)).1
      | ok c => exact (ho c rfl).1
    · cases o with
      | error e => exact (same_run hraw hJ (h e)).2
      | ok c => exact (ho c rfl).2

end

/-- **A host that agrees with the transcript prints what the replay printed.**
Let `H` be a transcript with no raw judgement, as a bundle's is, and `J` a
table of answers that agrees with it. If a program's replay over `H` from
a state ends with no question missed, its run over the host from that
state has the same end and the same state: the same questions asked, the
same answers found, the same things logged. (The names are the paper's,
which cites the statement: `H`, `q` and `prog` clash with none of its
metavariables.) -/
theorem run_agrees {H : Env} {J : Std.HashMap String Judgement} (hraw : ∀ q, H.raw.find? q = none)
    (hJ : Agrees H J) {α : Type} (prog : Prog α) {s s' : State} {out : Except String α}
    (h : Replay.run H s (Prog.run prog) = (out, s')) (hm : s'.logs.missing = #[]) :
    Replay.run (hostOf H J) s (Prog.run prog) = (out, s') :=
  ((same_run hraw hJ prog).1 s out s' h hm).2

/-- **A view the verifier accepted prints the bundle's text over any host
that agrees with the record.** For a view the model computes (`viewRun`),
of a statement, that passed the verifier's check against the text `t`, and
any table of answers that agrees with the transcript's: the view's program,
run over that host from the transcript's own world in the view's context,
answers `t`. -/
theorem viewOk_agrees (I : Inputs) (R : Transcript) (E : Meta) (S : Stmt) (clean : Bool) (v : View) (t : TeX)
    {x : RenderIn Prog String} (hx : viewRun I.width v S = some x) (h : viewOk I R E S clean v t = true)
    (hraw : ∀ k, R.env.raw.find? k = none) {J : Std.HashMap String Judgement} (hJ : Agrees R.env J) :
    ∃ s', Replay.run (hostOf R.env J) (Replay.initial (hostOf R.env J)) (Prog.run (x.run (R.view v).ctx)) = (.ok t, s') := by
  unfold viewOk at h
  rw [hx] at h
  simp only at h
  split at h
  · rename_i t' s' hrun
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
    obtain ⟨⟨⟨rfl, -⟩, hmiss⟩, -⟩ := h
    exact ⟨s', run_agrees hraw hJ _ hrun hmiss⟩
  · exact absurd h (by simp)

/-- The same, of the transcript a bundle's file gives (`transcriptOf`), which
holds no raw judgement. -/
theorem viewOk_agrees_transcriptOf (I : Inputs) (terms : Array Node) (judgements : Array Judgement) (E : Meta) (S : Stmt)
    (clean : Bool) (v : View) (t : TeX) {x : RenderIn Prog String} (hx : viewRun I.width v S = some x)
    (h : viewOk I (transcriptOf I terms judgements) E S clean v t = true)
    {J : Std.HashMap String Judgement} (hJ : Agrees (transcriptOf I terms judgements).env J) :
    ∃ s', Replay.run (hostOf (transcriptOf I terms judgements).env J) (Replay.initial (transcriptOf I terms judgements).env)
      (Prog.run (x.run ((transcriptOf I terms judgements).view v).ctx)) = (.ok t, s') :=
  viewOk_agrees I _ E S clean v t hx h (envOf_raw terms judgements) hJ

end Imprimatur.Model
