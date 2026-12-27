module
public import Revision.ZMBases
public import Revision.ZMMap

/-! The image of the bounded algebra is closed under bounded L² limits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)

theorem descends {x : B μ} (hx : x.vec ∈ room (B.pull hf).range) :
    ∃ y, B.pull hf y = x := by
  let L : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ _ hf
  have hc : IsClosed (Set.range L) := L.isometry.isClosedEmbedding.isClosed_range
  have hs := into (B.pull hf).range hc (by
    rintro _ ⟨a,rfl⟩
    exact ⟨a.vec,(B.pull_vec hf a).symm⟩)
  obtain ⟨u,hu⟩ := hs hx
  have he := Lp.coeFn_compMeasurePreserving u hf
  change (L u : Ω → ℝ) =ᵐ[μ] u ∘ f at he
  rw [hu] at he
  obtain ⟨c,hc⟩ := x.bound
  have hb : ∀ᵐ z ∂ν, ‖u z‖ ≤ max c 0 := by
    have hme : MeasurableSet {z | ‖u z‖ ≤ max c 0} :=
      measurableSet_le (Lp.stronglyMeasurable u).measurable.norm measurable_const
    have ht : ∀ᵐ z ∂μ.map f, ‖u z‖ ≤ max c 0 := by
      apply (ae_map_iff hf.measurable.aemeasurable hme).mpr
      filter_upwards [x.ae.symm.trans he] with z hz
      exact (congrArg norm hz.symm).le.trans ((hc z).trans (le_max_left _ _))
    rwa [hf.map_eq] at ht
  obtain ⟨y,hy⟩ := B.realize _ (Lp.stronglyMeasurable u).aestronglyMeasurable
    (le_max_right _ _) hb
  exact ⟨y,B.ext ((B.pull_ae hf _).trans
    ((hy.comp_tendsto hf.quasiMeasurePreserving.tendsto_ae).trans (he.symm.trans x.ae)))⟩

end Katznelson.Lifting.Fibres
end
