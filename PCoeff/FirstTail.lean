module

public import PCoeff.EarlyMarker
public import PCoeff.PieceVolume

/-! # Exponential volume of first-return tails -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


theorem cap_meas (k : ℕ) : MeasurableSet (cap (1:Fin k → ℝ)) := by
  have he : cap (1:Fin k → ℝ) =
      (⋂ i, {x : Fin k → ℝ | 0 < x i}) ∩ {x | (∑ i, x i) ≤ 1} := by
    ext z
    simp only [cap_one,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
    (measurable_pi_apply i)).inter (measurableSet_le (by fun_prop) measurable_const)

theorem pack_volume (hA : Walk r A r) (hJ : Walk r J r)
    (S : Finset (Gaps r A J)) :
    (∑ i ∈ S, vol (marked A J i.val)) = volume.real
      (⋃ i ∈ S, piece (marked A J i.val)) := by
  symm
  apply measureReal_biUnion_finset
  · intro i _ j _ he
    exact (FirstGap.disjoint hA hJ he).mono Set.inter_subset_right Set.inter_subset_right
  · intro i _
    exact (cap_meas k).inter (marked_walk hA hJ i.property.1).raw_open.measurableSet
  exact fun _ _ ↦ (tall_one k).cut_finite _

def size (i : Gaps r A J) := length (Rauzy.segment A J i.val)
def mass (i : Gaps r A J) := vol (marked A J i.val)

theorem pack_total (hA : Walk r A r) (hJ : Walk r J r) (S : Finset (Gaps r A J)) :
    (∑ i ∈ S, mass i) ≤ total k := by
  unfold mass
  rw [pack_volume hA hJ]
  exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left) (tall_one k).cap_finite

theorem pack_tail (hA : Walk r A r) (hJ : Walk r J r)
    (h : Decay r (J++A++J) D ρ) (n : ℕ)
    (S : Finset (Gaps r A J)) (hl : ∀ i ∈ S, (k:ℝ)*D^n < size i) :
    (∑ i ∈ S, mass i) ≤ ρ^n * (total k+1) := by
  unfold mass
  rw [pack_volume hA hJ]
  refine le_trans ?_ (h.tail ((hJ.append hA).append hJ) (reach_self _) n le_rfl)
  refine measureReal_mono ?_ (measure_ne_top_of_subset Set.sdiff_subset (tall_one k).cap_finite)
  refine Set.iUnion₂_subset fun i hi z hz ↦ ⟨hz.1,?_⟩
  exact fun hy ↦ (hl i hi).not_ge (fast_segment hA hJ i.property hz.2 hy)

end Speed

end PMix.Fixed
