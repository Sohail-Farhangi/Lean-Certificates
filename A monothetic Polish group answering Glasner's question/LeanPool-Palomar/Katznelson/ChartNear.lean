module
public import Katznelson.DialsReal

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Stage
open Spin

variable {m n : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

def budget : ℝ := min (Rows.grain A.M / 8 / A.Q) (O.S.ν / O.S.P)

theorem budget_pos : 0 < A.budget := by
  have := A.q_pos
  have := A.hm
  have := O.S.hp
  have := O.S.hn
  unfold budget Rows.grain
  positivity

theorem panel_close (v w : Fin A.M → ℝ)
    (h : ∀ l, ∃ j : ℤ, |w l - v l - j| ≤ A.budget) :
    A.H.Side (A.panel v) (A.panel w) := by
  refine ⟨⟨0,A.hm⟩,fun b l _ => ?_⟩
  obtain ⟨j,hj⟩ := h l
  let k := j * (A.Q:ℤ)
  have hp := A.q_pos
  have he : |w l * A.Q - v l * A.Q - (k:ℝ)| ≤ Rows.grain A.M / 8 := by
    have ht := (le_div_iff₀ hp).mp (hj.trans (min_le_left _ _))
    rw [← abs_of_pos hp,← abs_mul] at ht
    unfold k
    push_cast
    simpa only [sub_mul] using ht
  have hd : |wt (v l * A.Q) b - wt (w l * A.Q) b| ≤ Rows.grain A.M := by
    rw [abs_sub_comm]
    exact (wt_change _ _ _ k).trans (by linarith)
  refine ⟨hd,fun hn => ?_⟩
  have h₁ := (wt_peak (v l * A.Q)).1 b
  have h₂ := (wt_peak (w l * A.Q)).1 b
  have hh : ¬(0 < wt (v l * A.Q) b ∧ 0 < wt (w l * A.Q) b) := by
    rintro ⟨ha,hb⟩
    have hm : (1:ℝ) ≤ A.M := by exact_mod_cast A.hm
    have hg : Rows.grain A.M ≤ 1 :=
      (div_le_self (by positivity) hm).trans (div_le_self zero_le_one hm)
    have hs := slot_change ha hb (he.trans (by linarith))
    apply hn
    simp only [panel,hs,add_smul]
    rw [show k • A.gen l = 0 from A.q_kills _ _,add_zero]
  rw [abs_le] at hd
  change wt _ _ ≤ _ ∧ wt _ _ ≤ _
  by_cases ha : 0 < wt (v l * A.Q) b
  · have := not_lt.mp (fun hb => hh ⟨ha,hb⟩)
    constructor <;> linarith [h₁.1,h₂.1]
  constructor <;> linarith [h₁.1,h₂.1]

theorem image_close (x y : (Fin A.M → ℝ) × Speakers n)
    (hv : ∀ l, ∃ j : ℤ, |y.1 l - x.1 l - j| ≤ A.budget)
    (hw : ∀ l, ∃ j : ℤ, |y.2 l - x.2 l - j| ≤ A.budget) :
    dist (A.image y) (A.image x) ≤ κ := by
  have he : Play O A.H (A.panel x.1,fun j => x.2 j * O.S.P)
      (A.panel y.1,fun j => y.2 j * O.S.P) none := by
    refine ⟨A.panel_close _ _ hv,fun l => ?_⟩
    obtain ⟨j,hj⟩ := hw l
    have hp : 0 < (O.S.P : ℝ) := by exact_mod_cast O.S.hp
    have ht := (le_div_iff₀ hp).mp (hj.trans (min_le_right _ _))
    rw [← abs_of_pos hp,← abs_mul] at ht
    exact ⟨j,by simpa [lead,sub_mul] using ht⟩
  simpa [image,mult] using A.bound _ _ _ he

end Katznelson.FiniteRotation.Stage
end
