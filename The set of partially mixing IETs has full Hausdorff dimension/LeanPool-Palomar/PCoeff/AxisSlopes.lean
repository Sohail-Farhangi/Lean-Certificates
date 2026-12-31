module

public import PCoeff.AxisSigned

/-! # Reading the interior ranks directly from the two words -/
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

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


theorem inside (T : ℝ → ℝ) (m n : ℕ) (a u t : ℝ) :
    shade T (m+1) (n+1) a u (a-u) t = rank T n (T u) t - rank T m (T a) t := by
  rw [shade,delta,rank_succ,rank_succ,band,sub_sub_cancel]
  ring

theorem from_right (hi : Function.Injective (fun i : ℕ ↦ T^[i] (T a)))
    (hc : ∀ i < m, 1 ≤ α + shade T (m+1) (j+1) a b (a-b) (T^[i+1] a))
    (hs : 0 ≤ α + shade T (m+1) (j+1) a b (a-b) a)
    (h₀ : shade T (m+1) (j+1) a b (a-b) 0 = 0)
    (hr : b < r) (hd : delta T (j+1) (m+1) b a r = 0) (hu : 0 ≤ r)
    (ht : 0 ≤ t) : 0 ≤ α + shade T (m+1) (j+1) a b (a-b) t := by
  have h (w z : ℝ) (hw : α + shade T (m+1) (j+1) a b (a-b) w < 0) (hz : z ≤ w) :=
    show α + shade T (m+1) (j+1) a b (a-b) z ≤ α + shade T (m+1) (j+1) a b (a-b) w from by
      simp only [inside,← add_sub_assoc] at hw ⊢
      refine below hi ?_ hw hz
      intro i hu
      rw [add_sub_assoc,← inside,← Function.iterate_succ_apply]
      exact hc i hu
  by_contra! hn
  have he := h t 0 hn ht
  rw [h₀] at he
  rcases le_or_gt r a with hv|hv
  · have hf : shade T (m+1) (j+1) a b (a-b) r = -1 := by rw [shade,hd,band_on (by simpa only [sub_sub_cancel] using hr) hv,zero_sub]
    have hh : α + shade T (m+1) (j+1) a b (a-b) r < 0 := by linarith only [hf,hn,he]
    linarith only [h r 0 hh hu,hf,h₀]
  have hf : shade T (m+1) (j+1) a b (a-b) r = 0 := by
    rw [shade,hd,band,sub_sub_cancel,probe,probe,ite_eq_left hr,ite_eq_left hv]
    ring
  have hh : α + shade T (m+1) (j+1) a b (a-b) r < 0 := by linarith only [hf,hn,he]
  linarith only [h r a hh hv.le,hs,hh]


theorem from_left (hc : ∀ i < j, 0 ≤ α + shade T (m+1) (j+1) a b (a-b) (T^[i+1] (b)))
    (hs : 0 ≤ α + shade T (m+1) (j+1) a b (a-b) (b))
    (hr : r ≤ a) (hd : delta T (j+1) (m+1) b a r = shade T (m+1) (j+1) a b (a-b) u)
    (hu : r ≤ u) (ht : t ≤ u) : 0 ≤ α + shade T (m+1) (j+1) a b (a-b) t := by
  have h (w z : ℝ) (hw : α + shade T (m+1) (j+1) a b (a-b) w < 0) (hz : w ≤ z) :=
    show α + shade T (m+1) (j+1) a b (a-b) z ≤ α + shade T (m+1) (j+1) a b (a-b) w from by
      simp only [inside,← add_sub_assoc] at hw ⊢
      refine above ?_ hw hz
      intro i hu
      rw [add_sub_assoc,← inside,← Function.iterate_succ_apply]
      exact hc i hu
  by_contra! hn
  have he := h t u hn ht
  rcases lt_or_ge (b) r with hv|hv
  · have hf : shade T (m+1) (j+1) a b (a-b) r = shade T (m+1) (j+1) a b (a-b) u - 1 := by
      rw [shade,hd,band_on (by simpa only [sub_sub_cancel] using hv) hr]
    have hh : α + shade T (m+1) (j+1) a b (a-b) r < 0 := by linarith only [hf,hn,he]
    linarith only [h r u hh hu,hf]
  have hf : shade T (m+1) (j+1) a b (a-b) r = shade T (m+1) (j+1) a b (a-b) u := by
    rw [shade,hd,band,sub_sub_cancel,probe,probe,ite_eq_right hv.not_gt,ite_eq_right hr.not_gt]
    ring
  have hh : α + shade T (m+1) (j+1) a b (a-b) r < 0 := by linarith only [hf,hn,he]
  linarith only [h r (b) hh hv,hs,hh]


end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
