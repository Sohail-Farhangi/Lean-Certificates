module

public import PCoeff.WingCross

/-! # Reaching the test band from any fixed bounded band -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}


theorem enter (h : W.Joined Y) (hB : 2 ≤ B) :
    ∀ᶠ m : ℕ in atTop, ∀ (s : ℤ) (H : ℕ → Row S.base.dim) (b : ℕ),
    Ordinary s m → Trail Y s H b m → ∀ t ∈ band B (H b),
    ∃ e ≤ m, t ∈ band W.test.test.B (H (b+e)) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop B)] with m hm s H b hs hh t ht
  apply W.crossing h hs hh _ ht.2
  have hb : 0 < B := by linarith
  calc
    _ ≤ (1:ℝ)/2 := one_div_le_one_div_of_le (by norm_num) (by linarith [W.test.test.two])
    _ = B * (1/(2*B)) := by field_simp
    _ ≤ (2:ℝ)^m * (|t| * total (H b)) := mul_le_mul hm ht.1 (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hh.pow le_rfl) (abs_nonneg _)

end Wings

end Thread

end PMix.Fixed
