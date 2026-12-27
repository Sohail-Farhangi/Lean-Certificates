module
public import Revision.XWPeriod
public import Revision.ABessel
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! A unit-modulus character phase in complex L². Take correlations by subtracting in the circle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

def e (z : UnitAddCircle) : ℂ := z.toCircle
theorem e_add (a b) : e (a + b) = e a * e b := by
  simp only [e,AddCircle.toCircle_add,Circle.coe_mul]
theorem e_zero : e 0 = 1 := by simp [e]
theorem e_inj : Function.Injective e := fun _ _ h =>
  AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) (Subtype.ext h)
theorem ce : Continuous e := continuous_subtype_val.comp AddCircle.continuous_toCircle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

def wave (f : C(X,UnitAddCircle)) : C(X,ℂ) := ⟨e ∘ f,ce.comp f.continuous⟩
def vector (f : C(X,UnitAddCircle)) := (ContinuousMap.toLp 2 μ ℂ) (wave f)

theorem pair (f g : C(X,UnitAddCircle)) :
    inner ℂ (vector μ f) (vector μ g) = ∫ x, e (g x - f x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (wave f),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) μ (wave g)] with x hx hy
  unfold vector
  rw [hx,hy,RCLike.inner_apply,sub_eq_add_neg,e_add]
  change e (g x) * (starRingEnd ℂ) (e (f x)) = _
  rw [e,e,e,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]


end Katznelson.Lifting.Averaging.Phase
end
