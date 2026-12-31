module

public import PCoeff.FabricPartition

/-! # Computing the unnormalized suspension measure -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


theorem zone_meas {X : Type*} [MeasurableSpace X] {F : ℝ → ℝ → X}
    (hm : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2)) {E : Set X} (hE : MeasurableSet E)
    (w r l : ℝ) : MeasurableSet ((Ico 0 w ×ˢ Ico 0 r) ∩
      {q : ℝ × ℝ | F (l+q.1) q.2 ∈ E}) :=
  (measurableSet_Ico.prod measurableSet_Ico).inter
    (hE.preimage (hm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)))

theorem patch_meas {E : Set B.Points} (he : MeasurableSet E) (i : Fin k) :
    MeasurableSet (B.patch i E) :=
  zone_meas (F:=B.put) B.mput he (B.w i) (B.r i) (B.L i)

theorem part_meas {E : Set B.Points} (he : MeasurableSet E) (i : Fin k) :
    MeasurableSet (B.part i E) :=
  (B.patch_meas he i).preimage (measurable_id.add measurable_const)

theorem area_sum (E : Set B.Points) (he : MeasurableSet E) :
    B.area E = ∑ i, volume (B.patch i E) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)).IsAddRightInvariant
  rw [B.area_apply,B.partition,measure_iUnion (fun _ _ h ↦ B.apart E h) (B.part_meas he),
    tsum_fintype]
  simp only [part,measure_preimage_add_right]

theorem patch_finite (E : Set B.Points) (i : Fin k) : volume (B.patch i E) ≠ ⊤ := by
  refine measure_ne_top_of_subset inter_subset_left ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

end Sheet

end Fabric

end PMix.Fixed
