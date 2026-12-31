module

public import PMix.Wave

/-! # A two-lobe filter for localizing spectral mass on the scale of a block -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))

def filterOp (l : ℕ) := poly U up (range l) (fun _ ↦ 1) -
    poly U (fun i ↦ up (i+2*l)) (range l) (fun _ ↦ 1)

def filtered (l : ℕ) (f : H) := ∑ j ∈ range l, (U (up j) f - U (up (j+2*l)) f)

theorem filter_apply (l : ℕ) (z : RepresentationSpectrum U) :
    filterOp U l z = wave l (turn U z) := by
  rw [filterOp,ContinuousMap.sub_apply,poly_apply,poly_apply,wave,mul_sub,mul_one,comb,
    Finset.sum_mul]
  simp only [one_mul,turn_time,Nat.cast_add,mul_add,phase_add]

theorem filter_calc (l : ℕ) (f : H) :
    spectralCalculus U (filterOp U l) f = filtered U l f := by
  rw [filterOp,map_sub,_root_.sub_apply,poly_op,poly_op,filtered,sum_sub_distrib]
  simp


theorem filter_bound (l : ℕ) (f : H) :
    ‖filtered U l f‖^2 ≤
      (l*2:ℝ)^2 * (law U f).real (core l) + ((l:ℝ)/4)^2 * ‖f‖^2 := by
  let E := turn U ⁻¹' core l
  have hm : MeasurableSet E := turn_meas U (core_meas l)
  have hi := multiplier_upper U f (filterOp U l) hm (R:=l*2) (by
    intro z _
    rw [filter_apply]
    exact wave_norm _ _)
  have ho := multiplier_upper U f (filterOp U l) hm.compl (R:=(l:ℝ)/4) (by
    intro z hz
    rw [filter_apply]
    exact (lt_of_not_ge hz).le)
  have h₁ : (law U f).real (core l) = (vectorSpectralMeasure U f).real E := by
    rw [law,measureReal_def,Measure.map_apply (turn_meas U) (core_meas l)]
    rfl
  have h₂ : (vectorSpectralMeasure U f).real Eᶜ ≤ ‖f‖^2 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (vectorSpectralMeasure_mass U _)
  rw [← filter_calc,h₁,← vectorSpectralMeasure_mass U (spectralCalculus U (filterOp U l) f)]
  change (vectorSpectralMeasure U (spectralCalculus U (filterOp U l) f)).real Set.univ ≤ _
  simpa only [Set.union_compl_self] using
    (measureReal_union_le (μ:=vectorSpectralMeasure U (spectralCalculus U (filterOp U l) f))
      E Eᶜ).trans (add_le_add hi (ho.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))))

end PMix.Motion
