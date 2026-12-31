module

public import PCoeff.RankCompare
public import PCoeff.RankRotate
public import PCoeff.RankPiece

/-! # Endpoint and interior probes of a branch -/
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


open Defect.Riding

theorem branch_probe {B : List (Fin k)} (hn : B.Nodup) (hf : ∀ i, i ∈ B)
    (hx : ∀ i, 0 < x i) (ha : a ∈ piece B x j) (hu : u ∈ Icc 0 (x i)) :
    probe (position B x i+u) a = position B (vector [j]) i +
      if j=i then probe u (a-position B x i) else 0 := by
  rw [Traverse.Region.vector_one,← prior_span B (Pi.single j 1) i,single_dotProduct,one_mul,
    Barrier.prior_check hn hf hx]
  by_cases he : j=i
  · subst j
    simp only [lt_self_iff_false,↓reduceIte,zero_add,probe,sub_lt_iff_lt_add,add_comm u]
  rw [ite_eq_right he,add_zero]
  have hl : position B x j ∈ piece B x j := ⟨le_rfl,lt_add_of_pos_right _ (hx j)⟩
  have hi : position B x i ∈ piece B x i := ⟨le_rfl,lt_add_of_pos_right _ (hx i)⟩
  by_cases ho : position B x j < position B x i
  · have hh := Prism.Hinge.Rank.ordered hn hx (hf j) (hf i) he hl hi ho.le
    rw [probe,ite_eq_left (ha.2.trans_le (hh.trans (le_add_of_nonneg_right hu.1))),ite_eq_left ho]
  have hh := Prism.Hinge.Rank.ordered hn hx (hf i) (hf j) (Ne.symm he) hi hl (le_of_not_gt ho)
  rw [probe,ite_eq_right (((add_le_add_right hu.2 _).trans hh).trans ha.1).not_gt,ite_eq_right ho]

end RankBand

end PMix.Fixed
