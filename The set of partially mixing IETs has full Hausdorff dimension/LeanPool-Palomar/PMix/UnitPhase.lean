module

public import PMix.ReturnEigen
public import PMix.EscapePhase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Normalizing a recurrent complex multiplier -/
@[expose] public section
noncomputable section
open Filter Topology PMix.Tower Real
namespace PMix

theorem unit_of_powers {q : ℕ → ℕ} {z : ℂ} (hq : Tendsto q atTop atTop)
    (ht : Tendsto (fun j ↦ z^(q j)) atTop (𝓝 1)) : ‖z‖ = 1 := by
  have he : Tendsto (fun j ↦ ‖z‖^(q j)) atTop (𝓝 1) := by
    simpa only [norm_one,norm_pow] using ht.norm
  rcases lt_trichotomy ‖z‖ 1 with hl|hh|hr
  · have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hl).comp hq
    exact (one_ne_zero (tendsto_nhds_unique he hh)).elim
  · exact hh
  · have h' := ((tendsto_pow_atTop_atTop_of_one_lt hr).comp hq).eventually
      (eventually_ge_atTop 2)
    have hm : (2:ℝ) ≤ 1 := ge_of_tendsto he h'
    norm_num at hm

theorem exists_phase {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, phase t = z := by
  let t := Complex.arg z / (2*π)
  have he : phase t = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz,Complex.ofReal_one,one_mul] at h
    rw [phase,show 2*π*t = Complex.arg z by
      unfold t; field_simp, mul_comm]
    exact h
  have hh : phase (Int.fract t) = z := by
    calc
      _ = phase (Int.fract t) * phase ⌊t⌋ := by simp
      _ = _ := by rw [← phase_add,Int.fract_add_floor,he]
  refine ⟨_,⟨?_,Int.fract_lt_one t⟩,hh⟩
  exact lt_of_le_of_ne (Int.fract_nonneg _) (by
    intro he'
    rw [← he',phase_zero] at hh
    exact hne hh.symm)

end PMix
