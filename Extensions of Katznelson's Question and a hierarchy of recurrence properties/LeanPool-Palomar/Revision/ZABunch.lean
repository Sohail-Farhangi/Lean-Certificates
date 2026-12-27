module
public import Revision.ZAReduce
public import Revision.ZProduct
public import Revision.ZAPStop

/-! Products of centered finite-rank functions with mutually distinct labels, and an arbitrary base multiplier. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
open Branch
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace Drift
variable (F : Drift φ) {Y : Base φ} {p q r : Poly} {i j : ℕ}
def Lit (Y : Base φ) (i : ℕ) (p : Poly) (x : R) :=
  Letter Y (F.group i p) x ∧ Y.e x = 0

def Fresh (i : ℕ) (p : Poly) (Q : Set Poly) := ∀ q ∈ Q, ¬ Branch.Near (i+1) p q
def Within (d : ℕ) (Q : Set Poly) := ∀ p ∈ Q, p.natDegree ≤ d+1

inductive Bunch (Y : Base φ) (i : ℕ) : Set Poly → R → Prop
  | base {x} : x ∈ Y.S → Bunch Y i ∅ x
  | add {p Q x z} : F.Lit Y i p x → Fresh i p Q → Bunch Y i Q z →
      Bunch Y i (insert p Q) (x*z)
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
