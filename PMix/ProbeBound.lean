module

public import PMix.ProbeWindow

/-! # Spectral upper bound for a probe of variable lag -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))

def probeOp (l d : ℕ) := poly U up (range l) (fun _ ↦ 1) -
    poly U (fun i ↦ up (i+d)) (range l) (fun _ ↦ 1)

def tested (l d : ℕ) (f : H) := ∑ j ∈ range l, (U (up j) f - U (up (j+d)) f)

theorem probe_apply (l d : ℕ) (z : RepresentationSpectrum U) :
    probeOp U l d z = probe l d (turn U z) := by
  rw [probeOp,ContinuousMap.sub_apply,poly_apply,poly_apply,probe,mul_sub,mul_one,comb,
    Finset.sum_mul]
  simp only [one_mul,turn_time,Nat.cast_add,mul_add,phase_add]

theorem probe_calc (l d : ℕ) (f : H) :
    spectralCalculus U (probeOp U l d) f = tested U l d f := by
  rw [probeOp,map_sub,_root_.sub_apply,poly_op,poly_op,tested,sum_sub_distrib]
  simp


theorem probe_bound (l d : ℕ) (ε : ℝ) (f : H) :
    ‖tested U l d f‖^2 ≤
      (l*2:ℝ)^2 * (law U f).real (window l d ε) + ((l:ℝ)*ε)^2 * ‖f‖^2 := by
  let E := turn U ⁻¹' window l d ε
  have hm : MeasurableSet E := turn_meas U (window_meas l d ε)
  have hi := multiplier_upper U f (probeOp U l d) hm (R:=l*2) (by
    intro z _
    rw [probe_apply]
    exact probe_norm _ _ _)
  have ho := multiplier_upper U f (probeOp U l d) hm.compl (R:=(l:ℝ)*ε) (by
    intro z hz
    rw [probe_apply]
    exact (lt_of_not_ge hz).le)
  have h₁ : (law U f).real (window l d ε) = (vectorSpectralMeasure U f).real E := by
    rw [law,measureReal_def,Measure.map_apply (turn_meas U) (window_meas l d ε)]
    rfl
  have h₂ : (vectorSpectralMeasure U f).real Eᶜ ≤ ‖f‖^2 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq (vectorSpectralMeasure_mass U _)
  rw [← probe_calc,h₁,← vectorSpectralMeasure_mass U (spectralCalculus U (probeOp U l d) f)]
  change (vectorSpectralMeasure U (spectralCalculus U (probeOp U l d) f)).real Set.univ ≤ _
  simpa only [Set.union_compl_self] using
    (measureReal_union_le (μ:=vectorSpectralMeasure U (spectralCalculus U (probeOp U l d) f))
      E Eᶜ).trans (add_le_add hi (ho.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))))

end PMix.Motion
