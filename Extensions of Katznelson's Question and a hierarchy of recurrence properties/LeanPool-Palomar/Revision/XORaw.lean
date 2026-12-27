module
public import Revision.XOCocycle

/-! §1.5. A measurable generator gives an everywhere-defined cocycle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.One
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Reduction
variable {Z : Process} {K : Type} [Group K] (a : Z.Y → K)

theorem iter_add (i j : ℤ) (z : Z.Y) : iterate (Z:=Z) a (i+j) z =
    iterate (Z:=Z) a i (Z.R j z) * iterate (Z:=Z) a j z := by
  induction i using Int.induction_on with
  | zero => rw [zero_add,iter_zero,one_mul]
  | succ i h =>
    rw [show (i:ℤ)+1+j = (i:ℤ)+j+1 by omega, iter_next, iter_next a (i:ℤ), h, Z.add, mul_assoc]
  | pred i h =>
    rw [show -(i:ℤ)-1+j = -(i:ℤ)+j-1 by omega, iter_prev, iter_prev a (-(i:ℤ)), h,
      show -(i:ℤ)+j-1 = -(i:ℤ)-1+j by omega, Z.add, mul_assoc]

variable [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]

def raw (ha : Measurable a) : Raw Z K where
  c := iterate (Z:=Z) a
  add := iter_add (Z:=Z) a
  meas j := by
    induction j using Int.induction_on with
    | zero => exact measurable_const
    | succ i h =>
      simp_rw [funext (iter_next (Z:=Z) a (i:ℤ))]
      exact (ha.comp (Z.mp _).measurable).mul h
    | pred i h =>
      simp_rw [funext (iter_prev (Z:=Z) a (-(i:ℤ)))]
      exact (ha.comp (Z.mp _).measurable).inv.mul h

end Katznelson.Lifting.One
end
