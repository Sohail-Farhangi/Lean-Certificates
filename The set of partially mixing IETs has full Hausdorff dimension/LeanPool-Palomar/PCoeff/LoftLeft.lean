module

public import PCoeff.LoftSlopes

/-! # The upper endpoint obstruction from the second top branch -/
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


theorem left_all (ha : T^[n] a = a-d) (hb : T^[m+1] a = b)
    (hj : m+1+l = n+(j+1))
    (hc : ∀ i < j, 0 ≤ α + shade T n l a b d (T^[i+1] (a-d)))
    (hs : 0 ≤ α + shade T n l a b d (a-d))
    (hr : r ≤ a) (hd : delta T l n b a r = shade T n l a b d u)
    (hu : r ≤ u) (ht : t ≤ u) : 0 ≤ α + shade T n l a b d t := by
  have h (w z : ℝ) (hw : α + shade T n l a b d w < 0) (hz : w ≤ z) :=
    leftward ha hb hj hc hw hz
  by_contra! hn
  have he := h t u hn ht
  rcases lt_or_ge (a-d) r with hv|hv
  · have hf : shade T n l a b d r = shade T n l a b d u - 1 := by
      rw [shade,hd,band_on hv hr]
    have hh : α + shade T n l a b d r < 0 := by linarith only [hf,hn,he]
    linarith only [h r u hh hu,hf]
  have hf : shade T n l a b d r = shade T n l a b d u := by
    rw [shade,hd,band,probe,probe,ite_eq_right hv.not_gt,ite_eq_right hr.not_gt]
    ring
  have hh : α + shade T n l a b d r < 0 := by linarith only [hf,hn,he]
  linarith only [h r (a-d) hh hv,hs,hh]

end Loft
end Relay
end RankBand
end PMix.Fixed
