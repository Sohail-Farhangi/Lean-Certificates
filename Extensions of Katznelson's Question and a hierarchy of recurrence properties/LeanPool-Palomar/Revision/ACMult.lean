module
public import Revision.ACSignal

/-! Fixed L∞ multipliers and the integral of a translated product are bounded real-linear readouts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree
open scoped ComplexConjugate
namespace Clock
variable {Z : Process}
namespace Signal

def mult (a : Signal Z) : Space Z →L[ℝ] Space Z :=
  (ContinuousLinearMap.mul ℝ ℂ).holderL Z.μ ∞ 2 2 ((a.mem ∞).toLp a.val)

theorem mult_vec (a c : Signal Z) : a.mult c.vec = (a.pair c).vec := by
  apply Lp.ext
  have h := (ContinuousLinearMap.mul ℝ ℂ).coeFn_holder (r:=2)
    ((a.mem ∞).toLp a.val) c.vec
  apply EventuallyEq.trans h
  apply EventuallyEq.trans _ (a.pair c).ae.symm
  filter_upwards [(a.mem ∞).coeFn_toLp,c.ae] with z h₁ h₂
  rw [h₁,h₂]
  rfl

theorem inner_vec (a c : Signal Z) : ⟪a.vec,c.vec⟫ = ∫ z, (c z * conj (a z)).re ∂Z.μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [a.ae,c.ae] with z h₁ h₂
  rw [h₁,h₂,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  rfl

def value (Z : Process) : Space Z →L[ℝ] ℝ := innerSL ℝ (const Z 1).vec

theorem read (a : Signal Z) : value Z a.vec = ∫ z, (a z).re ∂Z.μ := by
  change ⟪(const Z 1).vec,a.vec⟫ = _
  simp [inner_vec,const]

theorem turn_value (a : Signal Z) (j : ℤ) : value Z (a.turn j).vec = value Z a.vec := by
  rw [read,read]
  have h := integral_map (μ:=Z.μ) (Z.mp j).measurable.aemeasurable
    (f:=fun z => (a z).re) (Complex.continuous_re.measurable.comp a.meas).aestronglyMeasurable
  rw [(Z.mp j).map_eq] at h
  exact h.symm

end Signal
end Clock

end Katznelson.Lifting.Averaging
end
