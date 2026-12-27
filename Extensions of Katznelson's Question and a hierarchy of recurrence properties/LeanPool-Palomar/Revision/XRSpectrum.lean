module
public import Revision.XRDiscrete

/-! The usual real relative discrete spectrum criterion: finite invariant modules with coefficients over the base are total in L². -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Y Z : Process} (q : Levels.Factor Y Z)
def RelDiscrete := room (members q) = ⊤
theorem relative_spectrum (s : BasedStep (Y:=Y) (Z:=Z) q.π) :
    RelDiscrete q := by
  classical
  apply Submodule.eq_top_iff'.mpr
  intro f
  refine Lp.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun g : Lp ℝ 2 Y.μ => g ∈ room (members q)) ?_ ?_ ?_ f
  · intro c t ht hm
    let a := t.indicator (fun _ => c)
    have h : ∃ r : ℝ, ∀ y, ‖a y‖ ≤ r := by
      refine ⟨‖c‖,fun y => ?_⟩
      by_cases hy : y ∈ t <;> simp [a,hy]
    let b := B.make Y.μ a (measurable_const.indicator ht) h
    rw [Lp.simpleFunc.coe_indicatorConst,
      show indicatorConstLp 2 ht hm.ne c = b.vec from Lp.ext
        (indicatorConstLp_coeFn.trans (b.ae.trans B.make_rep).symm)]
    exact discrete q s b
  · exact fun _ _ _ _ _ hx hy => (room (members q)).add_mem hx hy
  exact Submodule.isClosed_topologicalClosure _


end Katznelson.Lifting.Fibres
end
