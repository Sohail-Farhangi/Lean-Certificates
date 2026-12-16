module
public import Katznelson.Tolls

/-! A walk with large real charge meets separated levels immediately before positive moves. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tolls
open Finset

variable {L k W : ℕ} {d : ℕ → ℝ}

theorem cross {a : ℝ} (ha : 0 ≤ a) (hu : ∀ i < L, |d i| ≤ 1)
    (h : a < drift d L) :
    ∃ i : Fin L, 0 < d i.val ∧ a - 1 < drift d i.val ∧ drift d i.val ≤ a := by
  induction L with
  | zero => simp only [drift_zero] at h; linarith
  | succ L ih =>
    by_cases he : drift d L ≤ a
    · have hh := (le_abs_self _).trans (hu L (by omega))
      rw [drift_succ] at h
      exact ⟨⟨L,by omega⟩,by dsimp; linarith,by dsimp; linarith,he⟩
    obtain ⟨i,h₁,h₂,h₃⟩ := ih (fun i hi => hu i (by omega)) (not_le.mp he)
    exact ⟨i.castSucc,h₁,h₂,h₃⟩

theorem spaced (hu : ∀ i < L, |d i| ≤ 1)
    (h : k * (2*(W:ℝ)+2) < drift d L) :
    ∃ f : Fin k → Fin L, (∀ j, 0 < d (f j).val) ∧
      ∀ j l, j < l → drift d (f j).val + 2*W < drift d (f l).val := by
  have hc (j : Fin k) := cross (a:=(j.val:ℝ)*(2*W+2)) (by positivity) hu
    (lt_trans (mul_lt_mul_of_pos_right (by exact_mod_cast j.isLt : (j.val:ℝ) < k)
      (by positivity)) h)
  choose f hf h₁ h₂ using hc
  refine ⟨f,hf,fun j l hj => ?_⟩
  have hg : (j.val:ℝ)+1 ≤ l.val := by exact_mod_cast (show j.val+1 ≤ l.val from hj)
  nlinarith [h₂ j,h₁ l,mul_le_mul_of_nonneg_right hg (show 0 ≤ 2*(W:ℝ)+2 by positivity)]

end Katznelson.Tolls
end
