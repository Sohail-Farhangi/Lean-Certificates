module
public import Revision.ZABMultiply
public import Revision.ZABLift
public import Revision.ZABDichotomy
public import Revision.ZMax

/-! The enlarged invariant algebra is admissible provided the stationary finite-rank and vanishing-correlation tests pass. -/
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
variable {F} {d : ℕ} {Q W : Set Poly} {x y z : R}
namespace Stage
variable (s : F.Stage Y i d)
def extension (s : F.Stage Y i d) : Subalgebra ℝ R :=
  (F.space Y i d).toSubalgebra (base_mem Y.S.one_mem) fun _ _ hx hz => s.mul hx hz

theorem admissible {T : Set R} (hl : ∀ x, Letter Y (F.group i 0) x → Shields φ T x)
    (hd : ∀ x, (∀ᶠ n : ℤ in atTop, φ.m (F.move 0 n x * x) = 0) → Shields φ T x) :
    Admits φ (F.group d 0) T s.extension := by
  refine ⟨?_,fun _ ha _ hx => s.invariant ha hx⟩
  intro x hx t ht
  change x ∈ Submodule.span ℝ (F.atoms Y i d) at hx
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul,map_zero]
  | smul r _ _ h => rw [smul_mul_assoc,map_smul,h,smul_zero]
  | add _ _ _ _ h k => rw [add_mul,map_add,h,k,add_zero]
  | mem x hx =>
    rcases s.dichotomy hx (p:=0) (by simp) with h|h
    · exact hl x h t ht
    exact hd x h t ht

include s in
theorem captures {T : Set R} (hm : Maximal (Admits φ (F.group d 0) T) Y.S)
    (hl : ∀ x, Letter Y (F.group i 0) x → Shields φ T x)
    (hd : ∀ x, (∀ᶠ n : ℤ in atTop, φ.m (F.move 0 n x * x) = 0) → Shields φ T x)
    (hp : p.natDegree ≤ d+1) (hx : Letter Y (F.group i p) x) : x ∈ Y.S :=
  hm.2 (s.admissible hl hd) (fun _ h => base_mem h) (s.include_letter hp hx)
end Stage
end Drift

end Katznelson.Lifting.Averaging.ZeroMean
end
