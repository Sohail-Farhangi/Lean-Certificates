module

public import PCoeff.ScoreCover

/-! # A measurable right-endpoint test over interval rows -/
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


def share (G I : Set ℝ) := volume.real (G ∩ I)

def tally (G : Set ℝ) (L : List (Fin k)) (x z : Fin k → ℝ) :=
  ∑ i, z i * share G (piece L x i)

def weight (p : Rows (Fin k)) (x z : Fin k → ℝ) (G : Set ℝ) :=
  tally G p.top x (Suspend.up p z) + tally G p.bottom x (dn p z)

theorem share_ico (hG : MeasurableSet G) {c : ℝ} :
    share G (Set.Ico a b ∪ Set.Ico b c) = share G (Set.Ico a b) + share G (Set.Ico b c) := by
  unfold share
  rw [Set.inter_union_distrib_left]
  refine measureReal_union ?_ (hG.inter measurableSet_Ico)
    (measure_ne_top_of_subset (Set.inter_subset_right) (by simp))
    (measure_ne_top_of_subset (Set.inter_subset_right) (by simp))
  exact Set.disjoint_left.mpr fun _ h h' ↦ h.2.2.not_ge h'.2.1

end Edge

end PMix.Fixed
