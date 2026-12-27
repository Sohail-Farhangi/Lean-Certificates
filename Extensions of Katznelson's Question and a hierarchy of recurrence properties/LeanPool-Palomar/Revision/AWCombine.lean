module
public import Revision.AWDisk

/-! Finite averages of disk signals and their exact L² representatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
namespace Disk
variable {Z : Process}

def blend (α : Weight) (f : ℤ → Disk Z) : Disk Z where
  val y := α.avg fun t => f t y
  meas := Finset.measurable_fun_sum _ fun _ _ => measurable_const.smul (f _).meas
  bd y := by
    apply (norm_sum_le _ _).trans
    conv_rhs => rw [← α.mass]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (α.nn i)]
    exact mul_le_of_le_one_right (α.nn i) ((f _).bd y)

theorem blend_vec (α : Weight) (f : ℤ → Disk Z) :
    (blend α f).vec = α.avg (fun t => (f t).vec) := by
  apply Lp.ext
  apply EventuallyEq.trans (blend α f).sig.ae
  symm
  apply (Lp.coeFn_finsetSum Finset.univ
    (fun i => α.w i • (f (α.t i)).vec)).trans
  rw [show (blend α f).sig.val = (∑ i, α.w i • (f (α.t i)).val) from
    funext fun y => by rw [Finset.sum_apply]; rfl]
  apply eventuallyEq_sum
  intro i _
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [(f (α.t i)).sig.ae] with x hx
  exact congrArg (α.w i • ·) hx

def gap (a b : Disk Z) : Disk Z where
  val y := (2:ℝ)⁻¹ • (a y - b y)
  meas := (measurable_const (a:=(2:ℝ)⁻¹)).smul (a.meas.sub b.meas)
  bd y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith [norm_sub_le (a y) (b y), a.bd y, b.bd y]

end Disk
end Walsh

end Katznelson.Lifting.Averaging
end
