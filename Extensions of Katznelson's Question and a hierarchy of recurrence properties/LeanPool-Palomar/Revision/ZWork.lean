module
public import Revision.ZEnergy
public import Revision.ZRespect

/-! The movable coefficients have the same total quadratic cost at every time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' : Acts R} {g : Sym R}
namespace Tile
variable (P : Tile Y H)
theorem force (z : R) :
    ∑ i, φ.m (P.signal z i * P.signal z i) = φ.m (z*z*Y.e (P.op z * z)) := by
  rw [← P.energy,mul_sum,map_sum]
  apply sum_congr rfl
  intro i _
  unfold signal
  rw [mul_mul_mul_comm]

theorem sig_zero {x y : R} (h : Y.e (x*y) = 0) (i : P.I) :
    φ.m (P.signal x i * P.signal y i) = 0 := by
  unfold signal
  rw [mul_mul_mul_comm]
  exact (Y.trivial_iff _).mp h _ (Y.S.mul_mem (Y.mem _) (Y.mem _))

theorem constant (z : R) (ha : g ∈ H) (h : Respect Y g) :
    (∑ i, φ.m (P.signal (g z) i * P.u i)) = φ.m (P.op z * z) ∧
    (∑ i, φ.m (P.signal (g z) i * P.signal (g z) i)) = φ.m (z*z*Y.e (P.op z * z)) := by
  rw [P.work,P.force,P.local_op.2 g ha,← map_mul,← h.eqv,← map_mul,← map_mul,h.state,
    h.state]
  exact ⟨rfl,rfl⟩
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
