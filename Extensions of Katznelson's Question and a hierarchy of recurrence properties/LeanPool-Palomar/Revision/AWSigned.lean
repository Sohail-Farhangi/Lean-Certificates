module
public import Revision.AWAdjoint
public import Revision.AWCombine

/-! Half-differences and midpoints in the disk and in L². -/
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

def mid (a b : Disk Z) : Disk Z where
  val y := (2:ℝ)⁻¹ • (a y + b y)
  meas := (measurable_const (a:=(2:ℝ)⁻¹)).smul (a.meas.add b.meas)
  bd y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    linarith [norm_add_le (a y) (b y),a.bd y,b.bd y]

theorem gap_vec (a b : Disk Z) : (gap a b).vec = (2:ℝ)⁻¹ • (a.vec - b.vec) := by
  symm
  apply Lp.ext
  apply (Lp.coeFn_smul _ _).trans
  apply EventuallyEq.trans _ (gap a b).rep.symm
  filter_upwards [Lp.coeFn_sub a.vec b.vec,a.rep,b.rep] with x hx ha hb
  rw [Pi.smul_apply,hx,Pi.sub_apply,ha,hb]
  rfl

theorem mid_vec (a b : Disk Z) : (mid a b).vec = (2:ℝ)⁻¹ • (a.vec + b.vec) := by
  symm
  apply Lp.ext
  apply (Lp.coeFn_smul _ _).trans
  apply EventuallyEq.trans _ (mid a b).rep.symm
  filter_upwards [Lp.coeFn_add a.vec b.vec,a.rep,b.rep] with x hx ha hb
  rw [Pi.smul_apply,hx,Pi.add_apply,ha,hb]
  rfl
end Disk
end Walsh

end Katznelson.Lifting.Averaging
end
