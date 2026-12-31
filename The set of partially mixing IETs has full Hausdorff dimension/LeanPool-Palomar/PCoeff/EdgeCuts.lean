module

public import PCoeff.ScoreCover

/-! # The two right-end pieces in an elementary Rauzy step -/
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


def off (e : Arrow (Fin k)) (x y : Fin k → ℝ) := Set.Ico (∑ i, y i) ((∑ i, y i)+x e.loser)
def moved (q : Rows (Fin k)) (e : Arrow (Fin k)) (y : Fin k → ℝ) :=
  piece (q.losing e.side) y e.loser

theorem split_base (h : Cuts p q e x y) (hy : ∀ i, 0 < y i) (hx : 0 < x e.loser) :
    base x = base y ∪ off e x y := by
  unfold base off
  rw [h.length,Set.Ico_union_Ico_eq_Ico (sum_nonneg (fun i _ ↦ (hy i).le))
    (le_add_of_nonneg_right hx.le)]

theorem split_win (h : Cuts p q e x y) (hw : WidthStep e x y) :
    piece (p.winning e.side) x e.winner =
      piece (q.winning e.side) y e.winner ∪ off e x y := by
  unfold piece off
  rw [h.win,← h.win_tail,Set.Ico_union_Ico_eq_Ico
    (le_add_of_nonneg_right (by rw [hw.2.2.1]; exact sub_nonneg.mpr hw.2.1.le))
    (le_add_of_nonneg_right (hw.1 _).le)]
  rw [add_assoc,hw.2.2.1,sub_add_cancel]

theorem split_lose (h : Cuts p q e x y) (hw : WidthStep e x y) (he : e.winner ≠ e.loser) :
    piece (p.losing e.side) x e.winner =
      piece (q.losing e.side) y e.winner ∪ moved q e y := by
  unfold moved piece
  rw [h.lose _ he,h.moved,hw.2.2.2 _ he.symm,Set.Ico_union_Ico_eq_Ico
    (le_add_of_nonneg_right (by rw [hw.2.2.1]; exact sub_nonneg.mpr hw.2.1.le))
    (le_add_of_nonneg_right (hw.1 _).le)]
  rw [add_assoc,hw.2.2.1,sub_add_cancel]

end Edge

end PMix.Fixed
