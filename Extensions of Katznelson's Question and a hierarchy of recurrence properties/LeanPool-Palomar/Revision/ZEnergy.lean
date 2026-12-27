module
public import Revision.ZHead

/-! A conditional Parseval identity for the fixed and the moving frame. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
namespace Tile
variable (P : Tile Y H)
def signal (z : R) (i : P.I) := z * Y.e (P.u i * z)

theorem energy (z : R) : ∑ i, Y.e (P.u i * z) * Y.e (P.u i * z) = Y.e (P.op z * z) := by
  change _ = Y.e ((∑ i, P.u i * Y.e (P.u i * z)) * z)
  rw [sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_right_comm,Y.pull' _ (Y.mem _)]

theorem work (z : R) :
    ∑ i, φ.m (P.signal z i * P.u i) = φ.m (P.op z * z) := by
  rw [← Y.total (P.op z*z),← P.energy,map_sum]
  apply sum_congr rfl
  intro i _
  unfold signal
  rw [mul_right_comm,mul_comm z]
  exact Y.tested _ _ (Y.mem _)
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
