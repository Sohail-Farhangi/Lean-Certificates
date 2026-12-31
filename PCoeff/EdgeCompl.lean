module

public import PCoeff.EdgeLoss

/-! # Exact partition of area into successes and failures -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem share_compl (hG : MeasurableSet G) (L : List (Fin k)) (hx : ∀ i, 0 < x i)
    (i : Fin k) :
    share G (piece L x i) + share Gᶜ (piece L x i) = x i := by
  have hd : Disjoint (G ∩ piece L x i) (Gᶜ ∩ piece L x i) :=
    Set.disjoint_left.mpr fun _ h h' ↦ h'.1 h.1
  unfold share
  rw [← measureReal_union hd (hG.compl.inter measurableSet_Ico)
    (piece_finite _ _ _ _) (piece_finite _ _ _ _),← Set.union_inter_distrib_right,
    Set.union_compl_self,Set.univ_inter,measureReal_def,piece,Real.volume_Ico,
    add_sub_cancel_left,ENNReal.toReal_ofReal (hx i).le]

theorem weight_compl (hG : MeasurableSet G) (p : Rows (Fin k)) (hx : ∀ i, 0 < x i)
    (z : Fin k → ℝ) :
    weight p x z G + weight p x z Gᶜ = height p z ⬝ᵥ x := by
  unfold weight tally dotProduct
  rw [add_add_add_comm,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_add,← mul_add,share_compl hG _ hx,share_compl hG _ hx,height_eq,add_mul]

end Edge

end PMix.Fixed
