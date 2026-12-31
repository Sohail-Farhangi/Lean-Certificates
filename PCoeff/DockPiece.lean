module

public import PCoeff.DockFiber
public import PCoeff.DockTruncate

/-! # Weighted mass over return blocks -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


theorem piece_le (C : Return.Cut r A J) (hs : Standard r) (hG : MeasurableSet G)
    (E : Finset (Block r A J 1)) :
    ∑ w ∈ E, (pairedLaw r A J).real (piece r A J G w) ≤ (pairedLaw r A J).real G := by
  have := law_one C hs
  have hd : (E : Set _).PairwiseDisjoint (piece r A J G) :=
    fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ ha hb ↦
      Set.disjoint_left.mp (C.disjoint 1 h) ha.2.1 hb.2.1
  rw [← measureReal_biUnion_finset hd (fun w _ ↦
    hG.inter ((C.meas w).prod (inlet_patch C hs).meas))]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ inter_subset_left)

theorem weight_le (C : Return.Cut r A J) (hs : Standard r) (hG : MeasurableSet G)
    (E : Finset (Block r A J 1)) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∑ w ∈ E, roof 1 w * (pairedLaw r A J).real (piece r A J G w) ≤
      R * (pairedLaw r A J).real G + R⁻¹^n * moment r A J (n+1) := by
  have := law_one C hs
  let μ := pairedLaw r A J
  have hl (w : Block r A J 1) : μ.real (piece r A J G w) ≤ ticket w :=
    measureReal_mono inter_subset_right
  refine (Finset.sum_le_sum (s:=E) fun w _ ↦
    truncation n (roof_nn C w) measureReal_nonneg (hl w) hR).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left (piece_le C hs hG E) hR.le)
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (ticket_moment C hs (n+1)).sum_le_tsum E fun w _ ↦
    mul_nonneg (pow_nonneg (roof_nn C w) _) measureReal_nonneg

end Dock
end PMix.Fixed
