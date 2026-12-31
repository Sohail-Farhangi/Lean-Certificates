module

public import PMix.Qualified

/-! # A common frequency band, already separated from the lattice

Choose the upper edge below one lattice spacing. If the height grows
by a factor at most B, no frequency jumps over the whole band.
-/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Real
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {δ B t : ℝ} {h : Row k} {M : Square k}

def band (B : ℝ) (h : Row k) := {t : ℝ | 1/(2*B) ≤ |t| * total h ∧ |t| * total h ≤ 1/2}

theorem Direction.band_upper (hh : Direction δ h) (ht : t ∈ band B h) :
    ‖t • h‖ ≤ 1/2 := by
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_total hh.nonneg) (abs_nonneg t)).trans ht.2

theorem Direction.band_apart [NeZero k] (hh : Direction δ h) (hd : 0 < δ) (B : ℝ) :
    Apart h (band B h) (min (δ * (1/(2*B))) (1/2)) := by
  intro t ht z hz
  by_cases he : z = 0
  · rw [he,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs]
    apply (min_le_left _ _).trans
    apply (mul_le_mul_of_nonneg_left ht.1 hd.le).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (((hh.spread 0).trans (le_abs_self _)).trans (abs_entry h 0)) (abs_nonneg t)
  apply (min_le_right _ _).trans
  have hp := norm_sub_norm_le z (t • h)
  linarith only [hp,hz.lower he,hh.band_upper ht]

theorem Direction.cross_band (hh : Direction δ h) (hb : Stretch B M)
    (hl : |t| * total h < 1/(2*B)) (hu : 1/(2*B) ≤ |t| * total (h ᵥ* M)) :
    t ∈ band B (h ᵥ* M) := by
  refine ⟨hu,?_⟩
  apply (mul_le_mul_of_nonneg_left (hb.grows _ hh.nonneg) (abs_nonneg t)).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hl.le hb.pos.le).trans
  have := hb.pos
  field_simp
  norm_num

end PMix.Window
