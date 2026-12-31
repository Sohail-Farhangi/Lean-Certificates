module

public import PCoeff.PortsThin

/-! # Empirical distribution functions with a strict cutoff -/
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


def probe (t a : ℝ) : ℝ := if a < t then 1 else 0

def band (a d t : ℝ) := probe t (a-d) - probe t a

theorem band_nn (hd : 0 ≤ d) (a t : ℝ) : 0 ≤ band a d t := by
  unfold band probe
  split_ifs <;> linarith

theorem band_on (hl : a-d < t) (hh : t ≤ a) : band a d t = 1 := by
  rw [band,probe,probe,ite_eq_left hl,ite_eq_right hh.not_gt,sub_zero]

def rank (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :=
  ∑ l ∈ Finset.range n, probe t (T^[l] a)

theorem rank_mono (T : ℝ → ℝ) (n : ℕ) (a : ℝ) (h : s ≤ t) :
    rank T n a s ≤ rank T n a t := by
  apply Finset.sum_le_sum
  intro l _
  unfold probe
  split_ifs <;> linarith

theorem rank_succ (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :
    rank T (n+1) a t = probe t a + rank T n (T a) t := by
  rw [rank,Finset.sum_range_succ',add_comm,Function.iterate_zero_apply]
  simp only [Function.iterate_succ_apply,rank]

theorem rank_split (T : ℝ → ℝ) (m n : ℕ) (a t : ℝ) :
    rank T (m+n) a t = rank T m a t + rank T n (T^[m] a) t := by
  simp only [rank,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [add_comm,Function.iterate_add_apply]

end RankBand

end PMix.Fixed
