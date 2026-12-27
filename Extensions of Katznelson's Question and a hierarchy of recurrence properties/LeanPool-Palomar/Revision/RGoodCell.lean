module
public import Revision.RLocal
public import Revision.RMatrix
public import Revision.UHit

/-! A conull coordinate relation can be imposed pointwise after shrinking a positive measurable cell. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


theorem refine_event {B : Set Z.Y} (hb : Z.Pos B) {P : Z.Y → Prop} (h : ∀ᵐ z ∂Z.μ, P z) :
    ∃ D : Set Z.Y, Z.Pos D ∧ D ⊆ B ∧ ∀ z ∈ D, P z := by
  let N := toMeasurable Z.μ {z | ¬ P z}
  have hn : Z.μ N = 0 := by unfold N; rw [measure_toMeasurable]; exact ae_iff.mp h
  refine ⟨B \ N,⟨hb.1.diff (measurableSet_toMeasurable _ _),?_⟩,Set.sdiff_subset,?_⟩
  · by_contra! hp
    have hh := measure_mono (μ:=Z.μ) (show B ⊆ B \ N ∪ N from by
      intro z hz; by_cases hh : z ∈ N
      · exact Or.inr hh
      · exact Or.inl ⟨hz,hh⟩)
    exact (not_le.mpr hb.2) (hh.trans ((measure_union_le _ _).trans (by simpa [hn] using hp)))
  · intro z hz
    by_contra hu
    exact hz.2 (subset_toMeasurable Z.μ _ hu)

def submodel {E : Type} [NormedRing E] (ρ : Curves.Model K E) (H : Subgroup K) :
    Curves.Model H E where
  rep := ρ.rep.comp H.subtype
  cont := ρ.cont.comp continuous_subtype_val
  faith := ρ.faith.comp Subtype.val_injective
  unitary x := ρ.unitary x

end Reduction

end Katznelson.Lifting
end
