module
public import Katznelson.Quats

/-! A continuous clock away from large values. Reading forward and negating the clock avoids inverse iterates. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset


variable {G : Type} [Group G] {M : ℕ} {c : G} {u : G → ℂ}

def gate (a : ℂ) := max 0 (min 1 (2*(1-‖a‖)))

def timer (c : G) (u : G → ℂ) : ℕ → G → ℝ
  | 0, _ => 0
  | n+1, x => 1 + gate (u x) * timer c u n (c*x)

theorem timer_eq (x : G) {n : ℕ} (h : ∃ i < n, 1 ≤ ‖u (c^i*x)‖) :
    timer c u (n+1) x = timer c u n x := by
  induction n generalizing x with
  | zero => simp at h
  | succ n ih =>
    obtain ⟨i,hi,hv⟩ := h
    change 1 + gate (u x) * timer c u (n+1) (c*x) = 1 + gate (u x) * timer c u n (c*x)
    cases i with
    | zero =>
      rw [pow_zero,one_mul] at hv
      have hz : gate (u x) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [hz,zero_mul,zero_mul]
    | succ j =>
      rw [pow_succ, mul_assoc] at hv
      rw [ih (c*x) ⟨j,by omega,hv⟩]

theorem timer_cont [TopologicalSpace G] [ContinuousMul G]
    (hu : Continuous u) (c : G) (n : ℕ) : Continuous (timer c u n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_const.add ((continuous_const.max (continuous_const.min
      (continuous_const.mul (continuous_const.sub hu.norm)))).mul
      (ih.comp (continuous_const.mul continuous_id)))

def amplitude (a : ℂ) := max (1/2 - ‖a‖) 0

theorem clock (x : G) (h : ∃ i < M, 1 ≤ ‖u (c^i*x)‖)
    (ha : amplitude (u x) ≠ 0) : -timer c u M (c*x) = 1 + -timer c u M x := by
  have he := timer_eq x h
  have hg : gate (u x) = 1 := by
    have hh : 0 < 1/2 - ‖u x‖ := lt_of_not_ge fun t => ha (max_eq_right t)
    rw [gate,min_eq_left (by linarith : (1:ℝ) ≤ 2*(1-‖u x‖)),max_eq_right zero_le_one]
  rw [timer, hg, one_mul] at he
  linarith

end Katznelson.CentralShift
end
