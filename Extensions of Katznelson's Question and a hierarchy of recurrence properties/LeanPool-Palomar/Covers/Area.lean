module
public import Covers.Longitude
public import Revision.HaarPhase

/-! Sphere area in height and longitude coordinates (up to the immaterial constant 2π). -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

def sphere (zt : ℝ × Torus) : Vec :=
  ![Real.sqrt (1-zt.1^2)*(ch 1 zt.2).re,Real.sqrt (1-zt.1^2)*(ch 1 zt.2).im,zt.1]

theorem sphere_cont : Continuous sphere := by
  have h : Continuous (fun zt : ℝ × Torus => Real.sqrt (1-zt.1^2)) :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt
  apply continuous_pi
  intro i
  fin_cases i
  · exact h.mul (Complex.continuous_re.comp ((ch_cont 1).comp continuous_snd))
  · exact h.mul (Complex.continuous_im.comp ((ch_cont 1).comp continuous_snd))
  exact continuous_fst

def latitude := (volume : Measure ℝ).restrict (Ioo (-1) 1)
def area : Measure Vec :=
  (latitude.prod (volume : Measure Torus)).map sphere

theorem area_planes : NoPlanes area := by
  let _ : NullSingletonClass (volume : Measure Torus) := ⟨fun x => by
    rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
    simp⟩
  intro p q r c h
  have hv : Continuous (fun x : Vec => p * x 0 + q * x 1 + r * x 2) := by fun_prop
  have ha := (isClosed_eq hv (continuous_const (y:=c))).measurableSet
  rw [area,Measure.map_apply sphere_cont.measurable ha]
  apply (Measure.measure_prod_null (ha.preimage sphere_cont.measurable)).mpr

  unfold latitude
  by_cases e : p ≠ 0 ∨ q ≠ 0
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have h₀ : 0 < Real.sqrt (1-z^2) := Real.sqrt_pos.mpr (by nlinarith [hz.1,hz.2])
    refine measure_mono_null ?_ ((linear_ae e ((c-r*z)/Real.sqrt (1-z^2))).measure_zero _)
    intro t ht
    change p*(Real.sqrt (1-z^2)*(ch 1 t).re) + q*(Real.sqrt (1-z^2)*(ch 1 t).im) +
      r*z = c at ht
    change _ = _ / _
    rw [eq_div_iff h₀.ne']
    linear_combination ht
  push Not at e
  obtain ⟨rfl,rfl⟩ := e
  have hr : r ≠ 0 := by tauto
  have hn : ∀ᵐ z ∂(volume : Measure ℝ).restrict (Ioo (-1) 1), z ≠ c / r :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  filter_upwards [hn] with z hz
  suffices he : (Prod.mk z) ⁻¹' (sphere ⁻¹' {x | (0:ℝ)*x 0 + 0*x 1 + r*x 2 = c}) = ∅ from
    by simp only [he,measure_empty,Pi.zero_apply]
  apply Set.eq_empty_of_forall_notMem
  intro t ht
  apply hz
  rw [eq_div_iff hr,mul_comm]
  change (0:ℝ) * _ + 0*_ + r*z = c at ht
  simpa using ht

theorem chart_levels (A : Atlas) (i : Index) (c : ℝ) :
    area {x | A.f i x = c} = 0 ∧ area {x | A.h i x = c} = 0 :=
  ⟨A.thinF i area area_planes c,A.thinH i area area_planes c⟩

end Katznelson.Eleven.Charts
end
