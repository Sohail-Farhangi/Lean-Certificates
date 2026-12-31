module

public import PCoeff.MosaicSmall
public import PCoeff.RowPreserves

/-! # Lebesgue invariance at the unnormalized scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


open scoped Function

theorem raw_partition (hx : ∀ i, 0 < x i) (hn : A.Nodup) (hf : ∀ i, i ∈ A) :
    Pairwise (Disjoint on (piece A x)) ∧ (⋃ i, piece A x i) = base x := by
  constructor
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj ↦ hij (piece_unique hx hi hj (hf i) (hf j))
  apply Set.Subset.antisymm (iUnion_subset (piece_subset_base hn hf hx))
  intro t ht
  rw [base,← spanLen_full hn hf x] at ht
  obtain ⟨j,_,hj⟩ := piece_exists hn ht
  exact Set.mem_iUnion.mpr ⟨j,hj⟩

theorem raw_preserves (hp : p.Valid) (hx : ∀ i, 0 < x i) :
    MeasurePreserving (p.iet x) (volume.restrict (base x)) (volume.restrict (base x)) := by
  have h (i : Fin k) :
      (volume.restrict (piece p.top x i)).map (p.iet x) = volume.restrict (piece p.bottom x i) := by
    have he : p.iet x =ᵐ[volume.restrict (piece p.top x i)] fun t => t + (position p.bottom x i - position p.top x i) :=
      (ae_restrict_mem (show MeasurableSet (piece p.top x i) from measurableSet_Ico)).mono
        fun _ hi => hp.iet_apply hx hi
    rw [Measure.map_congr he, ← piece_preimage x i p]
    exact ((measurePreserving_add_right _ _).restrict_preimage measurableSet_Ico).map_eq
  have hm := measurable_iet p x
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  obtain ⟨hsd,hsc⟩ := raw_partition hx hp.1 (fun j ↦ (hp.2.2 j).1)
  obtain ⟨htd,htc⟩ := raw_partition hx hp.2.1 (fun j ↦ (hp.2.2 j).2)
  have hs := Measure.restrict_iUnion_apply (μ := volume) (s := piece p.top x) hsd
    (fun _ => measurableSet_Ico) (hA.preimage hm)
  have ht := Measure.restrict_iUnion_apply (μ := volume) (s := piece p.bottom x) htd
    (fun _ => measurableSet_Ico) hA
  rw [hsc] at hs
  rw [htc] at ht
  rw [hs, ht]
  apply tsum_congr
  intro i
  rw [← Measure.map_apply hm hA, h]

end Mosaic

end PMix.Fixed
