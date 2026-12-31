module

public import PCoeff.FirstTail
public import PCoeff.MomentTail

/-! # A positive summability margin for each marked gap alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


theorem fast_gaps [NeZero k] (H : Arena r N) (hA : Walk r A r) (hJ : Walk r J r) :
    ∃ D ρ, Fast (fun i : Gaps r A J ↦ mass i) size D ρ k (total k + 1) := by
  obtain ⟨D,ρ,h⟩ := decay_exists H ((hJ.append hA).append hJ)
  exact ⟨D,ρ,fun _ ↦ measureReal_nonneg, fun _ ↦ length_pos _,
    by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k),
    add_nonneg (total_nn _) zero_le_one,h.growth,h.ratio,
    fun E ↦ (pack_total hA hJ E).trans (le_add_of_nonneg_right zero_le_one),
    pack_tail hA hJ h⟩

open Real in
theorem moment_gaps [NeZero k] (H : Arena r N) (hA : Walk r A r) (hJ : Walk r J r) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), Summable fun i : Gaps r A J ↦
      exp (-((k:ℝ)-σ)*log (size i)) := by
  obtain ⟨D,ρ,h⟩ := fast_gaps H hA hJ
  filter_upwards [h.moments] with σ hs
  refine Summable.of_nonneg_of_le (fun i ↦ (exp_pos _).le) ?_
    (hs.mul_left (((2:ℝ)^J.length)^k / total k))
  intro i
  have hi := h.pos i
  have hh : total k ≤ ((2:ℝ)^J.length * size i)^k * mass i :=
    marked_floor hA hJ i.property.1
  rw [mul_pow,← exp_log hi,← exp_nat_mul] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (total_pos k)]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans ?_
  rw [Real.rpow_def_of_pos hi]
  apply le_of_eq
  rw [show -((k:ℝ)-σ)*log (size i) = log (size i)*σ - (k:ℝ)*log (size i) by ring,
    exp_sub]
  field_simp

end Speed

end PMix.Fixed
