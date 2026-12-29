module
public import Covers.Taper

/-! The address cutoff saturates earlier on the guard than on the high signal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

def gleam (p : Gate) := taper (Switches.clip p.1.val) p.2
def bright (r : ℝ) (p : Gate) := Switches.clip (2*r) • gleam p
def dimmer (r : ℝ) := Switches.clip (2*r-1)

theorem dimmer_full {r : ℝ} (h : dimmer r ≠ 0) : Switches.clip (2*r) = 1 :=
  Switches.clip_one (by by_contra! he; exact h (Switches.clip_zero (by linarith)))

theorem bright_on {p : Gate} {r : ℝ} (h : dimmer r ≠ 0) (hp : p.1 = full) :
    ‖bright r p‖ = 1 := by
  rw [bright,dimmer_full h,one_smul,gleam,taper_norm (Switches.clip_mem _).1,hp]
  exact Switches.clip_one (show (1:ℝ) ≤ π/2 by rw [← Real.sin_pi_div_two]; exact Real.sin_le (by positivity))

theorem bright_norm (p : Gate) (r : ℝ) : ‖bright r p‖ ≤ 1 := by
  rw [bright,norm_smul,Real.norm_of_nonneg (Switches.clip_mem _).1,gleam,
    taper_norm (Switches.clip_mem _).1]
  exact (mul_le_of_le_one_left (Switches.clip_mem _).1 (Switches.clip_mem _).2).trans
    (Switches.clip_mem _).2

theorem bright_dist {p q : Gate} {δ : ℝ} (hd : 0 < δ) (h : Palette.Close δ p q) (r : ℝ) :
    dist (bright r p) (bright r q) ≤ 5*δ := by
  apply (shrink (Switches.clip_mem _)).trans
  rcases h with hh|⟨hp,hq⟩
  · rw [Prod.dist_eq,max_lt_iff,Subtype.dist_eq,Real.dist_eq] at hh
    exact taper_error (Switches.clip_mem _) hd
      (Switches.clip_close (hh.1.le.trans (by linarith))) (fun _ _ => hh.2.le)
  simp only [gleam,taper,hp,hq,shut,Switches.clip_zero le_rfl,zero_smul,dist_self]
  positivity

theorem bright_turn (m : Order) (p : Gate) (r : ℝ) :
    R m 1 (bright r p) = bright r (p.1, twist m.val 1 * p.2) := by
  rw [bright,gleam,R_smul,taper_turn]; rfl

theorem clip_cont : Continuous Switches.clip :=
  continuous_const.min (continuous_const.max continuous_id)

end Katznelson.Gears
end
