module
public import Katznelson.LocalLemma

/-! Complex rather than quaternion phase estimates, including the inverse multiplier with an arbitrary band order. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real


variable {B : ℕ} {f g : Line B} {b : Fin B} {m : ℕ} {ε δ : ℝ}

def phase (f : Line B) (b : Fin B) : ℂ := ch 1 (f b).phase

theorem phase_unit (f : Line B) (b : Fin B) : ‖phase f b‖ = 1 :=
  ch_norm _ _

theorem phase_step (h : Push b m ε f g) (hd : ε < δ) :
    ‖phase g b - ch 1 (root m) * phase f b‖ < δ := by
  have he := h.phase.trans_lt hd
  rw [twist_one,← rot_add,spin_dist,ch_add'] at he
  exact he

theorem inverse_step (h : Push b m ε f g) (hd : ε < δ) :
    ‖phase f b - (ch 1 (root m))⁻¹ * phase g b‖ < δ := by
  have hc : ch 1 (root m) ≠ 0 := norm_ne_zero_iff.mp (by rw [ch_norm]; norm_num)
  calc
    _ = ‖ch 1 (root m) * (phase f b - (ch 1 (root m))⁻¹ * phase g b)‖ :=
      by rw [norm_mul,ch_norm,one_mul]
    _ < δ := by
      rw [mul_sub,mul_inv_cancel_left₀ hc,norm_sub_rev]
      exact phase_step h hd

def theta (f : Line B) (b : Fin B) : ℝ := (angle (scores f) b).val

theorem later {j : Fin B} (h : Push b m ε f g) (hd : ε < δ) (hj : b < j)
    (ha : 0 < theta f j ∨ 0 < theta g j) :
    ‖phase g j - phase f j‖ < δ := by
  have hu : scores f b < 3 ∨ scores g b < 3 := by
    by_contra! hc
    have h₁ : theta f j = 0 := congrArg Subtype.val (dark hj hc.1)
    have h₂ : theta g j = 0 := congrArg Subtype.val (dark hj hc.2)
    simp [h₁,h₂] at ha
  have he := (h.late j hj hu).trans_lt hd
  rw [spin_dist] at he
  exact he


theorem angle_change (he : 0 ≤ ε) (hp : max (π/2*ε) ε < δ)
    (h : ∀ j, |scores g j - scores f j| ≤ ε) (j : Fin B) :
    |theta g j - theta f j| < δ := by
  rw [theta,theta,← Real.dist_eq,← Subtype.dist_eq]
  exact (angle_close he h).trans_lt ((le_max_left _ _).trans_lt hp)

theorem crest_two : 2 ≤ crest (scores f) b ↔ ∃ i < b, 2 ≤ scores f i := by
  refine ⟨fun h => ?_,fun ⟨i,hi,he⟩ => he.trans (under hi)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨b,Finset.mem_univ _⟩ (fun i => if i < b then scores f i else 0)
  unfold crest at h
  rw [hi] at h
  split at h
  · exact ⟨i,‹_›,h⟩
  norm_num at h

theorem guard_full (h : Push b m ε f g) (hc : crest (scores f) b < 2) :
    theta f b = π/2 ∧ theta g b = π/2 := by
  have he : angle (scores f) b = full :=
    lit fun i hi => (under hi).trans hc.le
  unfold theta
  rw [h.start le_rfl,he]
  exact ⟨rfl,rfl⟩

end Katznelson.Paper
end
