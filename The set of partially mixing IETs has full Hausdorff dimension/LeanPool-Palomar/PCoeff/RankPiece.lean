module

public import PCoeff.RankSorted

/-! # The order of two disjoint labels is independent of the sample points -/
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


theorem ordered (hn : A.Nodup) (hx : ∀ j, 0 < x j)
    (hi : i ∈ A) (hj : j ∈ A) (he : i ≠ j)
    (ha : a ∈ piece A x i) (hb : b ∈ piece A x j) (hc : a ≤ b) :
    position A x i + x i ≤ position A x j := by
  rcases Shape.rank0 hn (fun j ↦ (hx j).le) hi hj with h|h
  · rcases Shape.rank0 hn (fun j ↦ (hx j).le) hj hi with g|g
    · have ht := order_pair A hn hi hj
      rw [h,g,ite_eq_right he] at ht
      norm_num at ht
    exact (hb.2.not_ge (g.2.trans (ha.1.trans hc))).elim
  exact h.2

theorem arrange (hn : A.Nodup) (hx : ∀ j, 0 < x j)
    (hi : i ∈ A) (hj : j ∈ A)
    (ha : a ∈ piece A x i) (hb : b ∈ piece A x j) (hc : a ≤ b) :
    position A x i ≤ position A x j := by
  by_cases h : i = j
  · rw [h]
  exact (le_add_of_nonneg_right (hx _).le).trans (ordered hn hx hi hj h ha hb hc)

end Rank

end Hinge

end Prism
end PMix.Fixed
