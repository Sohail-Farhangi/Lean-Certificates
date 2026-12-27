module
public import Revision.Rigid

/-! Uniform returns force returns to every positive measurable set for all sufficiently close powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


open scoped Uniformity
variable {X : Type} [UniformSpace X] [MetrizableSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem back_set {A : Set X} (hA : MeasurableSet A) (hp : μ A ≠ 0) :
    ∃ V ∈ 𝓤 X, ∀ S : X → X, MeasurePreserving S μ μ →
      (∀ x, (x,S x) ∈ V) → μ (A ∩ S ⁻¹' A) ≠ 0 := by
  obtain ⟨K,hK,hc,hk⟩ := hA.exists_isCompact_lt_add (measure_ne_top μ _) hp
  have hn : μ K ≠ 0 := by intro h; simp [h] at hk
  obtain ⟨U,hs,ho,_,hu⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ _) hn
  obtain ⟨V,hv,hsub⟩ := (hc.nhdsSet_basis_uniformity (Filter.basis_sets _)).mem_iff.mp
    (ho.mem_nhdsSet.mpr (hK.trans hs))
  refine ⟨V,hv,fun S hm ht h => ?_⟩
  have ha : K ⊆ (A ∩ S ⁻¹' A) ∪ (S ⁻¹' (U \ A)) := by
    intro x hx
    by_cases hy : S x ∈ A
    · exact Or.inl ⟨hK hx,hy⟩
    exact Or.inr ⟨hsub (mem_iUnion₂.mpr ⟨x,hx,ht x⟩),hy⟩
  have he := (measure_mono (μ:=μ) ha).trans (measure_union_le _ _)
  rw [h,zero_add,hm.measure_preimage (ho.measurableSet.diff hA).nullMeasurableSet] at he
  exact (not_le.mpr hu) he

theorem extract_ae {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {A : Set Y} (hp : ν A ≠ 0) {P : Y → Prop} (ha : ∀ᵐ y ∂ν, P y) :
    ∃ y ∈ A, P y := by
  by_contra! h
  exact hp (measure_mono_null (fun y hy => h _ hy) (ae_iff.mp ha))

end Katznelson.ZeroCase
end
