module

public import PCoeff.Slice
public import PCoeff.Regenerate

/-! # Promotion of sampled radii to ball estimates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


theorem Law.event_mono {U V : Set ι} (P : Law ι) (h : U ⊆ V) : P.prob U ≤ P.prob V := by
  refine P.mono fun i ↦ ?_
  by_cases hi : i ∈ U
  · simp [hi,h hi]
  rw [Set.indicator_of_notMem hi]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

theorem Law.prob_le (P : Law ι) (U : Set ι) : P.prob U ≤ 1 :=
  (P.event_mono (subset_univ _)).trans_eq P.prob_univ

def inflate (d : ℕ) (A : ℝ) := (256:ℝ)^(d-1)*A

theorem inflate_ge (d : ℕ) (h : 1 ≤ A) : 1 ≤ inflate d A :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h

theorem discrete_face {n : ℕ} (hA : 1 ≤ A)
    (h : ∀ j < n, ∀ x : Space d,
      P.prob {i | ‖y i - x‖ ≤ rad j} ≤ (2:ℝ)^j * A * rad j^(d-1)) :
    Face P y (rad n) ((2:ℝ)^n * inflate d A) := by
  induction n with
  | zero =>
    intro x R hR
    have hr : 1 ≤ R := by simpa [rad,mesh] using hR
    have h₀ := one_le_mul_of_one_le_of_one_le (inflate_ge d hA) (one_le_pow₀ (n := d-1) hr)
    simpa only [pow_zero,one_mul] using (P.prob_le {i | ‖y i - x‖ ≤ R}).trans h₀
  | succ n ih =>
    intro x R hR
    have hr := (rad_pos _).trans_le hR
    have ha := zero_le_one.trans hA
    rcases le_total (rad n) R with he|he
    · refine (ih (fun j hj ↦ h j (by omega)) x R he).trans ?_
      have hi := zero_le_one.trans (inflate_ge d hA)
      rw [pow_succ]
      nlinarith only [show 0 ≤ (2:ℝ)^n * inflate d A * R^(d-1) by positivity]
    have hsub : {i | ‖y i - x‖ ≤ R} ⊆ {i | ‖y i - x‖ ≤ rad n} :=
      fun _ hi ↦ le_trans hi he
    refine (P.event_mono hsub).trans ((h n (by omega) x).trans ?_)
    rw [rad_next] at hR
    have hp := pow_le_pow_left₀ (rad_pos n).le (show rad n ≤ 256*R by linarith) (d-1)
    rw [mul_pow] at hp
    refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ (2:ℝ)^n * A by positivity)).trans ?_
    unfold inflate
    rw [pow_succ]
    nlinarith only [show 0 ≤ (2:ℝ)^n * A * 256^(d-1)*R^(d-1) by positivity]

end Radial

end PMix.Fixed
