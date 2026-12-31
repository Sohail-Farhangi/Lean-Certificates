module

public import PCoeff.TourBand
public import PCoeff.TourAdjust

/-! # Uniform positive band width in normalized coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


theorem Axis.band_normal {n : ℕ} (h : Axis p a b A B) (hl : growsAt p b (B++[a]) n l)
    (hv : growsAt p a (A++[b]) 1 v) (hx : x ∈ baseSet p)
    (hn : 8 ≤ n * Suspend.up p x b) :
    ∃ g, (Speed.length (l++v))⁻¹ ≤ g ∧ Band p a b (act p (l++v) x) g := by
  have hw := hl.1.append hv.1
  have ht := total_mono hw h.1 hx.1
  have hu := total_bound hw h.1 hx.1
  rw [hx.2] at ht hu
  rw [mul_one] at hu
  have hs := zero_lt_one.trans_le ht
  refine ⟨_,?_,(h.band hl hv hx hn).scale (inv_pos.mpr hs)⟩
  have h' := one_div_le_one_div_of_le hs hu
  simp only [one_div] at h'
  exact h'.trans (le_mul_of_one_le_right (inv_pos.mpr hs).le (by linarith))

end Order

end PMix.Fixed
