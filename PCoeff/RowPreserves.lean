module

public import PCoeff.RowPartition

/-! # Lebesgue preservation without reindexing the top row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

theorem measurable_iet (p : Rows (Fin k)) (x : Fin k → ℝ) : Measurable (p.iet x) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_id.add_const _).indicator measurableSet_Ico

theorem iet_preserves (hp : p.Valid) (hx : Normalized x) :
    MeasurePreserving (p.iet x) μ μ := by
  have h (i : Fin k) :
      (volume.restrict (piece p.top x i)).map (p.iet x) = volume.restrict (piece p.bottom x i) := by
    have he : p.iet x =ᵐ[volume.restrict (piece p.top x i)] fun t => t + (position p.bottom x i - position p.top x i) :=
      (ae_restrict_mem (show MeasurableSet (piece p.top x i) from measurableSet_Ico)).mono
        fun _ hi => hp.iet_apply hx.1 hi
    rw [Measure.map_congr he, ← piece_preimage x i p]
    exact ((measurePreserving_add_right _ _).restrict_preimage measurableSet_Ico).map_eq
  have hm := measurable_iet p x
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  obtain ⟨hsd,hsc⟩ := partition_piece hx hp.1 (fun j ↦ (hp.2.2 j).1)
  obtain ⟨htd,htc⟩ := partition_piece hx hp.2.1 (fun j ↦ (hp.2.2 j).2)
  have hs := Measure.restrict_iUnion_apply (μ := volume) (s := piece p.top x) hsd
    (fun _ => measurableSet_Ico) (hA.preimage hm)
  have ht := Measure.restrict_iUnion_apply (μ := volume) (s := piece p.bottom x) htd
    (fun _ => measurableSet_Ico) hA
  rw [hsc] at hs
  rw [htc] at ht
  unfold μ
  rw [hs, ht]
  apply tsum_congr
  intro i
  rw [← Measure.map_apply hm hA, h]


end Order

end PMix.Fixed
