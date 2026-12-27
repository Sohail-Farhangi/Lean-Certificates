module
public import Revision.UOpen

/-! A positive family of base points at which a common open cell is almost full. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Sections
open TopologicalSpace
open scoped ENNReal

variable {K : Type} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [IsFiniteMeasure ν] {Z : Process}

def quality (ν : Measure K) (A : Set (Z.Y × K)) (O : Set K) (n : ℕ) :=
  {z | ν (O \ (Prod.mk z ⁻¹' A)) < error ν O n}

theorem pick {A : Set (Z.Y × K)} (ha : MeasurableSet A)
    (hp : 0 < (Z.μ.prod ν) A) (n : ℕ) :
    ∃ O : Set K, IsOpen O ∧ 0 < ν O ∧ Z.Pos (quality (Z:=Z) ν A O n) := by
  let _ : Countable (↥(countableBasis K)) := countable_countableBasis K
  let W (i : Index K) := quality (Z:=Z) ν A (grid i) n
  have hw (i : Index K) : MeasurableSet (W i) := by
    have ht := ((opened i).measurableSet.preimage (measurable_snd (α:=Z.Y))).diff ha
    exact measurableSet_lt (measurable_measure_prodMk_left (ν:=ν) ht) measurable_const
  have h : ∃ i, 0 < Z.μ (W i) := by
    by_contra! no
    have hh (i : Index K) : ∀ᵐ z ∂Z.μ, z ∉ W i :=
      ae_iff.mpr (by simpa only [not_not] using! nonpos_iff_eq_zero.mp (no i))

    apply hp.ne'
    apply (Measure.measure_prod_null ha).mpr
    filter_upwards [ae_all_iff.mpr hh] with z hz
    change ν (Prod.mk z ⁻¹' A) = 0
    by_contra hk
    obtain ⟨i,hi⟩ := approx (ha.preimage (measurable_prodMk_left (x:=z)))
      (pos_iff_ne_zero.mpr hk) n
    exact hz i hi
  obtain ⟨i,hi⟩ := h
  refine ⟨grid i,opened i,?_,hw i,hi⟩
  by_contra! he
  have hn : W i = ∅ := by
    ext z
    simp [W,quality,error,nonpos_iff_eq_zero.mp he]
  rw [hn,measure_empty] at hi
  exact (lt_irrefl _) hi

end Sections

end Katznelson.Lifting
end
