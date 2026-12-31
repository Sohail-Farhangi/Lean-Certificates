module

public import PCoeff.LoftSlopes

/-! # The lower endpoint obstruction from the last top branch -/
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


theorem right_all (ha : T^[n] a = a-d) (hb : T^[m+1] a = b)
    (hj : m+1+l = n+(j+1)) (hi : Function.Injective (fun i : ℕ ↦ T^[i] (T a)))
    (hc : ∀ i < m, 1 ≤ α + shade T n l a b d (T^[i+1] a))
    (hs : 0 ≤ α + shade T n l a b d a)
    (h₀ : shade T n l a b d 0 = 0)
    (hr : a-d < r) (hd : delta T l n b a r = 0) (hu : 0 ≤ r)
    (ht : 0 ≤ t) : 0 ≤ α + shade T n l a b d t := by
  have h (w z : ℝ) (hw : α + shade T n l a b d w < 0) (hz : z ≤ w) :=
    rightward ha hb hj hi hc hw hz
  by_contra! hn
  have he := h t 0 hn ht
  rw [h₀] at he
  rcases le_or_gt r a with hv|hv
  · have hf : shade T n l a b d r = -1 := by rw [shade,hd,band_on hr hv,zero_sub]
    have hh : α + shade T n l a b d r < 0 := by linarith only [hf,hn,he]
    linarith only [h r 0 hh hu,hf,h₀]
  have hf : shade T n l a b d r = 0 := by
    rw [shade,hd,band,probe,probe,ite_eq_left hr,ite_eq_left hv]
    ring
  have hh : α + shade T n l a b d r < 0 := by linarith only [hf,hn,he]
  linarith only [h r a hh hv.le,hs,hh]

end Loft
end Relay
end RankBand
end PMix.Fixed
