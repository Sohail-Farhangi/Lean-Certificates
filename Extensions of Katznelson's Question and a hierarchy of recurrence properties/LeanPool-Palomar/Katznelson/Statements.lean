module
public import Katznelson.Coding
public import Katznelson.Force

/-! The two main targets and the quantifiers in the cardinal hierarchy.
All Borel laws carry Mathlib's topology of weak convergence. -/
@[expose] public section
namespace Katznelson
open TopologicalSpace

def FourWitness (R : Set ℕ) (Y : Binary) : Prop :=
  0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧ Y.Strict ∧ Y.Four ∧ Y.Avoids R

def FourTranslates : Prop := ∃ R Y, FourWitness R Y

def Necessary (R : Set ℕ) (P : Set Profile) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → ¬ T.Recurrent R → Nonempty (P ↪ T.Boundary)

def Prescribes (R : Set ℕ) (P : Set Profile) : Prop :=
  0 ∉ R ∧ Necessary R P ∧
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary)

def Prescription : Prop :=
  ∀ P : Set Profile, P.Nonempty → IsClosed P → ∃ R, Prescribes R P

def TestClass (Q : Type → Prop) (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → Q T.Boundary → T.Recurrent R

def TRn (n : ℕ) := TestClass (fun A => Nonempty (A ↪ Fin n))
def TRfin := TestClass (fun A => Finite A)
def TRcount := TestClass (fun A => Countable A)

end Katznelson
