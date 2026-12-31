module

public import PCoeff.LoftBalance

/-! # One charge for the last step and one for every preceding rank -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


theorem pay_tail (hd : 0 ≤ d) (hn : n ≤ m) (T : ℝ → ℝ) (b y : ℝ) :
    pay T b d y n + band b d (T^[m+1] y) ≤ pay T b d y (m+1) := by
  rw [pay, pay, Finset.sum_range_succ]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
    (fun _ _ _ ↦ band_nn hd _ _)) le_rfl

theorem opening (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d)
    (ha : Run p x f n d a) (hb : Run p x g l d b) (hg : p.jump g = p.jump f)
    (hy : y ∈ base x)
    (he : α = pay (p.iet x) b d y (m+1) - delta (p.iet x) l n b a y)
    (hm : j < m) :
    band b d ((p.iet x)^[m+1] y) ≤ α +
      shade (p.iet x) n l a b d ((p.iet x)^[j+1] y) := by
  have hh := exact_pay hp hx hy hb ha hg (j+1)
  have ht := pay_tail hd (show j+1 ≤ m by omega) (p.iet x) b y
  have hu := pay_tail hd (show 0 ≤ j by omega) (p.iet x) a y
  rw [show pay (p.iet x) a d y 0 = 0 by simp [pay]] at hu
  rw [he,shade]
  linarith only [hh,ht,hu]

theorem init (hd : 0 ≤ d) (he : α = pay T b d y (m+1) - delta T l n b a y) :
    band b d (T^[m+1] y) - band a d y ≤ α + shade T n l a b d y := by
  have ht := pay_tail hd (show 0 ≤ m by omega) T b y
  rw [show pay T b d y 0 = 0 by simp [pay]] at ht
  rw [he,shade]
  linarith only [ht]

end Loft
end Relay
end RankBand
end PMix.Fixed
