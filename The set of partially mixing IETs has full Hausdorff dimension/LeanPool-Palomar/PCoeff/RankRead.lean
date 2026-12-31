module

public import PCoeff.RankSorted

/-! # Ordering by lower-level counts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}


def below (t a : ℝ) : ℝ := if a ≤ t then 1 else 0

theorem below_anti (t : ℝ) : Antitone (below t) := by
  intro a b h
  unfold below
  split_ifs <;> norm_num
  linarith

theorem read (hf : Function.Injective f) (hg : Aligned f g) (hh : Aligned f h)
    (hs : ∀ t, ∑ i, below t (g i) ≤ ∑ i, below t (h i)) :
    ∀ i, h i ≤ g i := by
  intro i
  by_contra! hi
  apply (hs (g i)).not_gt
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i,Finset.mem_univ _,?_⟩
  · rcases lt_trichotomy (f i) (f j) with hj|hj|hj
    · have ht := hi.trans_le (hh _ _ hj)
      simp only [below,ite_eq_right ht.not_ge]
      split <;> norm_num
    · exact below_anti _ (by rw [← hf hj]; exact hi.le)
    · have ht := hg _ _ hj
      simp only [below,ite_eq_left ht]
      split <;> norm_num
  simp [below,hi.not_ge]

end Rank

end Hinge

end Prism
end PMix.Fixed
