module

public import PCoeff.EdgeCuts
public import PCoeff.EdgeShare

/-! # The winning row contributes one extra end strip -/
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


theorem win_share (h : Cuts p q e x y) (hw : WidthStep e x y) (hg : MeasurableSet G) :
    share G (piece (p.winning e.side) x e.winner) =
      share G (piece (q.winning e.side) y e.winner) + share G (off e x y) := by
  rw [split_win h hw,piece,h.win,off,← h.win_tail,share_ico hg]

theorem lose_share (h : Cuts p q e x y) (hw : WidthStep e x y) (he : e.winner ≠ e.loser)
    (hg : MeasurableSet G) :
    share G (piece (p.losing e.side) x e.winner) =
      share G (piece (q.losing e.side) y e.winner) + share G (moved q e y) := by
  rw [split_lose h hw he,moved,piece,piece,h.lose _ he,h.moved,share_ico hg]

theorem win_tally (h : Cuts p q e x y) (hw : WidthStep e x y)
    (hg : MeasurableSet G) (z : Fin k → ℝ) :
    tally G (p.winning e.side) x z - tally G (q.winning e.side) y z =
      z e.winner * share G (off e x y) := by
  rw [tally,tally,← Finset.sum_sub_distrib,Finset.sum_eq_single e.winner]
  · rw [win_share h hw hg]; ring
  · intro i _ hi
    simp only [piece,h.win,hw.2.2.2 _ hi,sub_self]
  simp

end Edge

end PMix.Fixed
