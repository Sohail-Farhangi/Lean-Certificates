module

public import PCoeff.EdgeWin

/-! # The opposite change on the losing row -/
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


theorem lose_tally (h : Cuts p q e x y) (hw : WidthStep e x y) (he : e.winner ≠ e.loser)
    (hg : MeasurableSet G) (hm : share G (off e x y) = share G (moved q e y))
    (z τ : Fin k → ℝ) (a : ℝ) (hz : ∀ i, τ i = z i + if i = e.loser then a else 0) :
    tally G (p.losing e.side) x z - tally G (q.losing e.side) y τ =
      (z e.winner - a) * share G (off e x y) := by
  have hr : piece (p.losing e.side) x e.loser = off e x y := by rw [piece,h.lose_tail]; rfl
  have hu (i : Fin k) : z i * share G (piece (p.losing e.side) x i) -
      τ i * share G (piece (q.losing e.side) y i) =
      (if i = e.winner then z e.winner * share G (off e x y) else 0) -
      (if i = e.loser then a * share G (off e x y) else 0) := by
    rw [hz]
    by_cases hi : i = e.winner
    · subst i
      rw [lose_share h hw he hg,← hm]
      simp [he]; ring
    by_cases hj : i = e.loser
    · subst i
      rw [hr,hm]
      simp [he.symm,moved]; ring
    simp [piece,h.lose _ hj,hi,hj,hw.2.2.2 _ hi]
  rw [tally,tally,← Finset.sum_sub_distrib]
  simp_rw [hu]
  rw [Finset.sum_sub_distrib]
  simp [sub_mul]

end Edge

end PMix.Fixed
