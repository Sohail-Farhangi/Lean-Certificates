module

public import PMix.Flare
public import PMix.EventCost

/-! # A one-column displacement controls phase deviations -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))



theorem off_zero (j : ℕ) (f : H) :
    ‖U (up j) f - f‖^2 ≤ 4 * (law U f).real (Set.Ioo 0 1) := by
  let E := turn U ⁻¹' (Set.Ioo 0 1)
  let F := spectralCoefficient U (up j) - 1
  have hm : MeasurableSet E := turn_meas U measurableSet_Ioo
  have hi := multiplier_upper U f F hm (R:=2) (by
    intro z _
    rw [show F z = phase (turn U z*j) - 1 by
      exact congrArg (· - 1) (turn_time U z j)]
    exact (norm_sub_le _ _).trans_eq (by norm_num))
  have ho := multiplier_upper U f F hm.compl (R:=0) (by
    intro z hz
    have hh := turn_mem U z
    have he : turn U z = 0 := le_antisymm (le_of_not_gt fun h ↦ hz ⟨h,hh.2⟩) hh.1
    simp only [F,ContinuousMap.sub_apply,ContinuousMap.one_apply,turn_time,he,
      zero_mul,phase_zero,sub_self,norm_zero,le_refl])
  have hs := (measureReal_union_le (μ:=vectorSpectralMeasure U (spectralCalculus U F f))
      E Eᶜ).trans (add_le_add hi ho)
  have hf : spectralCalculus U F f = U (up j) f - f := by
    rw [show F = spectralCoefficient U (up j) - 1 from rfl,
      map_sub,map_one,_root_.sub_apply,spectralCalculus_spectralCoefficient]
    rfl
  rw [Set.union_compl_self,measureReal_def,vectorSpectralMeasure_mass,hf] at hs
  rw [law,measureReal_def,Measure.map_apply (turn_meas U) measurableSet_Ioo]
  norm_num at hs
  exact hs

end PMix.Motion
