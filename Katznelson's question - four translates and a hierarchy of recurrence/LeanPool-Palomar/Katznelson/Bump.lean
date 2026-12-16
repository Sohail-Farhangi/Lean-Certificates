module
public import Katznelson.Blend

/-! A two-chart cover of the phase circle. Within the overlap of the
same chart, close-to-integral displacement gives *exact* displacement
of the chosen integer. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation

def clamp (x : ℝ) := min 1 (max 0 x)

theorem clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clamp_diff (x y : ℝ) : |clamp y - clamp x| ≤ |y-x| := by
  unfold clamp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

def bias (b : Bool) : ℝ := if b then 1/2 else 0

def slot (x : ℝ) (b : Bool) := round (x - bias b)

def wt (x : ℝ) (b : Bool) := clamp (3 - 8 * |x - bias b - (slot x b:ℝ)|)

theorem wt_peak (x : ℝ) : Peaked (wt x) := by
  refine ⟨fun _ => clamp_mem _,?_⟩
  suffices ∃ b, |x - bias b - (slot x b:ℝ)| ≤ 1/4 by
    obtain ⟨b,h⟩ := this
    exact ⟨b,min_eq_left (le_max_of_le_right (by linarith))⟩
  let z := round x
  have hz : |x-(z:ℝ)| ≤ 1/2 := abs_sub_round x
  by_cases he : |x-(z:ℝ)| ≤ 1/4
  · exact ⟨false,by simpa [slot,bias,z] using he⟩
  refine ⟨true,?_⟩
  simp only [slot,bias,↓reduceIte]
  rcases lt_abs.mp (not_le.mp he) with h|h
  · apply (round_le _ z).trans
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  apply (round_le _ (z-1)).trans
  push_cast
  rw [abs_le] at hz ⊢
  constructor <;> linarith

theorem wt_active {x : ℝ} {b : Bool} (h : 0 < wt x b) :
    |x - bias b - (slot x b:ℝ)| < 3/8 := by
  have he := lt_min_iff.mp h
  have hu := (lt_max_iff.mp he.2).resolve_left (lt_irrefl _)
  linarith

theorem wt_change (x y : ℝ) (b : Bool) (k : ℤ) :
    |wt y b - wt x b| ≤ 8 * |y-x-(k:ℝ)| := by
  let u := |x - bias b - (slot x b : ℝ)|
  let v := |y - bias b - (slot y b : ℝ)|
  have hv : v ≤ |y-x-(k:ℝ)| + u := by
    apply (round_le _ (slot x b + k)).trans
    push_cast
    rw [show y - bias b - ((slot x b:ℝ)+k) =
      y-x-(k:ℝ) + (x - bias b - slot x b) by ring]
    exact abs_add_le _ _
  have hu : u ≤ v + |y-x-(k:ℝ)| := by
    apply (round_le _ (slot y b - k)).trans
    push_cast
    rw [show x - bias b - ((slot y b:ℝ)-k) =
      y - bias b - slot y b - (y-x-(k:ℝ)) by ring]
    exact abs_sub _ _
  apply (clamp_diff (3-8*u) (3-8*v)).trans
  rw [abs_le]
  constructor <;> linarith

theorem slot_change {x y : ℝ} {b : Bool} {k : ℤ} (hx : 0 < wt x b) (hy : 0 < wt y b)
    (hh : |y-x-(k:ℝ)| ≤ 1/8) : slot y b = slot x b + k := by
  have hx' := abs_lt.mp (wt_active hx)
  have hy' := abs_lt.mp (wt_active hy)
  have hd := abs_le.mp hh
  have hl : ((slot x b:ℝ) + k - 1) < slot y b := by linarith
  have hu : (slot y b:ℝ) < slot x b + (k:ℝ) + 1 := by linarith
  have hl' : slot x b + k - 1 < slot y b := by exact_mod_cast hl
  have hu' : slot y b < slot x b + k + 1 := by exact_mod_cast hu
  omega

end Katznelson.FiniteRotation
end
