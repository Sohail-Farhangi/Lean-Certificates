module

public import PCoeff.RankBand

/-! # The discrepancy after deleting the two first points -/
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


theorem rotate (T : ℝ → ℝ) (m n : ℕ) (a t : ℝ) :
    rank T n (T^[m] a) t - rank T n a t =
      rank T m (T^[n] a) t - rank T m a t := by
  have h := rank_split T m n a t
  rw [add_comm m,rank_split] at h
  linarith only [h]

theorem delete_first (hb : T^[n] a = a-d) (hc : T^[m+1] a = c) (t : ℝ) :
    rank T n c t - rank T n a t - band a d t =
      rank T m (T (a-d)) t - rank T m (T a) t := by
  rw [← hc,rotate,hb,rank_succ,rank_succ,band]
  ring

theorem next_rank (hb : T^[n] a = a-d) (t : ℝ) :
    rank T n (T a) t = rank T n a t + band a d t := by
  have h := rotate T 1 n a t
  rw [hb,Function.iterate_one] at h
  have he (x : ℝ) : rank T 1 x t = probe t x := by simp [rank]
  rw [he,he] at h
  rw [band,← h]
  ring

end RankBand

end PMix.Fixed
