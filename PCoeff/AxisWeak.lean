module

public import PCoeff.AxisSigned

/-! # Weak ranks of arrivals and intervals open on the left -/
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


def weak (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :=
  ∑ j ∈ Finset.range n, (1 - probe (T^[j+1] a) t)

theorem pay_weak (T : ℝ → ℝ) (n : ℕ) (a b d : ℝ) :
    pay T b d a n = weak T n a b - weak T n a (b-d) := by
  rw [pay,weak,weak,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [band]; ring

theorem weak_diff (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :
    weak T n a t - rank T n (T a) t =
      ∑ i ∈ Finset.range n, if T^[i+1] a = t then (1:ℝ) else 0 := by
  rw [weak,rank,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.iterate_succ_apply]
  rcases lt_trichotomy (T^[i] (T a)) t with h|h|h
  · simp [probe,h,h.not_gt,h.ne]
  · simp [probe,h]
  simp [probe,h,h.not_gt,h.ne']

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
