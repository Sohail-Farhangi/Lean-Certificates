module
public import Katznelson.NilGeometry
public import Katznelson.Statements
public import Katznelson.Tests
public import Katznelson.Exception
public import Katznelson.Slot

/-! The exercise interface uses propositions, not placeholder proofs. -/
@[expose] public section
namespace Katznelson.Submission

def Sharp : Prop := ∃ R : Set ℕ, 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
    NilReturns R ∧ NilBohr.NilBohrRecurrent R ∧
    ChromaticNumber R 4 ∧ ∃ Y : Binary, Y.Strict ∧ Y.Four ∧ Y.Avoids R

def Minima : Prop := ∀ d : ℕ, 0 < d →
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4)

def BoundaryProblem : Prop := ∀ P : Set Profile, P.Nonempty → IsClosed P →
  ∃ R : Set ℕ, 0 ∉ R ∧ Necessary R P ∧
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary)

def Budget : Prop := ∀ (p K m d : ℕ) [Fact p.Prime], 2 ≤ K →
    3*(K*(p-1))/p ≤ d → d < m → ∀ a : ZMod p, a ≠ 0 →
    3*(K*(p-1))/p ≤ 3*K-1 ∧ ∀ c : Hamming.Word m p → Fin K,
      ∃ x y, x ≠ y ∧ Hamming.arc a d x y ∧ c x = c y

end Katznelson.Submission
