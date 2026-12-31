module

public import PMix.ObservationTest

/-! # Extending invariance from rational times -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Motion
open Set Filter MeasureTheory PMix.Variation
open scoped Topology

variable {X : Type*} [MeasurableSpace X] (H : Motion X) {ν : Measure X}

theorem of_rat (hm : ∀ t, Measurable (H.move t)) (hs : Stable ν (fun t ↦ H.move t))
    (h : ∀ q : ℚ, MeasurePreserving (H.move q) ν ν) [IsFiniteMeasure ν]
    (t : ℝ) : MeasurePreserving (H.move t) ν ν := by
  refine ⟨hm t,?_⟩
  ext s hme
  rw [Measure.map_apply (hm t) hme]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ν.real (H.move t ⁻¹' s) = ν.real s
  by_contra hne
  let ε := |ν.real (H.move t ⁻¹' s) - ν.real s|
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (hs ε (abs_pos.mpr (sub_ne_zero.mpr hne)))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have hu := hb (y := (q:ℝ)-t)
    (by rw [Real.dist_eq,sub_zero,abs_of_pos (sub_pos.mpr hq)]; linarith)
    _ (hme.preimage (hm t))
  have he : H.move ((q:ℝ)-t) ⁻¹' (H.move t ⁻¹' s) = H.move q ⁻¹' s := by
    ext x
    rw [mem_preimage,mem_preimage,← H.add,sub_add_cancel,mem_preimage]
  rw [he,(h q).measureReal_preimage hme.nullMeasurableSet,abs_sub_comm] at hu
  exact (lt_irrefl ε hu)

def together : Motion (X × X) where
  move t := Equiv.prodCongr (H.move t) (H.move t)
  zero _ := Prod.ext (H.zero _) (H.zero _)
  add _ _ _ := Prod.ext (H.add _ _ _) (H.add _ _ _)

end PMix.Sectors.Motion
