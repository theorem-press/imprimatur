/-! Statements whose pages say one thing, and some whose pages do not. -/

namespace Pages

/-! ## Conversions -/

/-- subtract, and then convert -/
theorem sub_then (a b : Nat) (c : Int) (h : ((a - b : Nat) : Int) = c) : ((a - b : Nat) : Int) = c := h

/-- convert, and then subtract -/
theorem then_sub (a b : Nat) (c : Int) (h : (a : Int) - (b : Int) = c) : (a : Int) - (b : Int) = c := h

/-- a variable says which numbers are meant -/
theorem half_int (a : Int) (h : a = 0) : a / 2 = 0 := by subst h; rfl

/-- one conversion, at one place -/
theorem one_cast (a : Nat) (c : Int) (h : (a : Int) = c) : (a : Int) = c := h

/-! ## A type that a definition names -/

/-- A name for the naturals, by a plain definition. -/
def Count : Type := Nat
/-- of a count -/
def full (_ : Count) : Prop := True
/-- of a natural, printed as `full` is -/
def whole (_ : Nat) : Prop := True
/-- `whole n` has a type too, since a `Count` is a natural: the text says two things -/
theorem named (n : Count) : full n := trivial

/-- A structure is a type of its own. -/
structure Sealed where
  /-- what is inside -/
  val : Nat
/-- of a sealed number -/
def kept (_ : Sealed) : Prop := True
/-- of a natural, printed as `kept` is -/
def bare (_ : Nat) : Prop := True
/-- `bare s` has no type: the text says one thing -/
theorem sealed (s : Sealed) : kept s := trivial

/-! ## Arguments that the notation hides -/

/-- A list whose elements the notation does not say. -/
inductive Tag (X : Type) where
  | tag

/-- Two of them side by side. -/
inductive Pair (X : Type) : Tag X → Tag X → Prop where
  | mk : Pair X .tag .tag

/-- the page does not say of what they are the tags -/
theorem hidden (X : Type) : Pair X .tag .tag := .mk

/-- `X` can be compared, and the page says so -/
theorem compared (X : Type) [DecidableEq X] (x : X) (n : Nat) : (if x = x then n else 2) = n := by simp

/-- of what numbers, the page does not say -/
theorem numerals : (0 : Nat) = 0 := rfl

/-- a block that says that there is something: `Exists` takes a level and a type, and the
page shows neither -/
theorem twice (a : Nat) (h : a = 0) : ∃ b : Nat, b + b = a := ⟨0, by subst h; rfl⟩

/-! ## A calculus -/

/-- Terms. -/
inductive Tm where
  | unit
  | lam (e : Tm)
  | app (e₁ e₂ : Tm)
deriving DecidableEq

/-- Values. -/
inductive Value : Tm → Prop where
  | unit : Value .unit
  | lam (e : Tm) : Value (.lam e)

/-- What closed terms are, of which the notation does not speak. -/
def Closed (_ : Tm) : Prop := True

/-- Steps: `V` is a value, by a convention; that a term is closed is left out. -/
inductive Step : Tm → Tm → Prop where
  | left {e e' : Tm} (f : Tm) : Step e e' → Step (.app e f) (.app e' f)
  | right {v f f' : Tm} : Value v → Step f f' → Step (.app v f) (.app v f')
  | done {e : Tm} : Closed e → Step (.app .unit e) e

/-- a value is written `V`, and it is said that it is one -/
theorem stuck (v e : Tm) (hv : Value v) (h : Step v e) : False := by
  cases hv <;> cases h

/-- How deep a term is applied. -/
def depth : Tm → Nat
  | .app e _ => depth e + 1
  | _ => 0

/-- The head of an application, and how deep it is. -/
def head (e : Tm) : Option (Tm × Nat) :=
  match e with
  | .app f _ => (head f).map fun (g, n) => (g, n + 1)
  | .unit => none
  | f => some (f, 0)

/-- Whether both are there. -/
def both (a b : Option Nat) : Bool :=
  match (a, b) with
  | (some _, some _) => true
  | _ => false

end Pages
