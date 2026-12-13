module

public import Szemeredi.MomentsFinite

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {J X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν ω β : ProbabilityMeasure (Cell J X)}
  {D : FaceAction S J X} {q : Ultrafilter S}


attribute [local instance] Ultrafilter.mul
open Sections (block Local)
open Szemeredi.Graph (field_le)


/-! ## Uniqueness of local integrated versions at singular output laws -/

variable [PartialOrder J] [StandardBorelSpace X] [Nonempty X]
    {I T R : Type} [Fintype I] [MeasurableSpace T] [CountablyGenerated T]
    [MeasurableSpace R] [CountablyGenerated R]
    {τ : Measure T} [IsProbabilityMeasure τ] {σ : Measure R} [IsProbabilityMeasure σ]
    {K : I → Set J} {H : Cell J X → ℝ} {A : Finset J}

omit [PartialOrder J] [StandardBorelSpace X] [Nonempty X] [CountablyGenerated T] in
theorem local_on_kept {f : I → Cell J X × T → ℝ} (h : Local (keep A K) f) :
    Measurable[field X (A : Set J)] (block τ f) := by
  let _ : MeasurableSpace (Cell J X) := field X (A : Set J)
  refine Sections.block_meas τ fun i => ?_
  refine (h.1 i).comp (show Measurable[_, (field X (keep A K i)).prod inferInstance]
    (@id (Cell J X × T)) from ?_)
  exact (measurable_fst.mono le_rfl (field_mono inter_subset_right)).prodMk measurable_snd

set_option maxHeartbeats 1100000 in
theorem version_transfer {f : I → Cell J X × T → ℝ} {g : I → Cell J X × R → ℝ}
    (h : Hierarchy ρ ω) (hl : IsLowerSet (A : Set J))
    (hk : ∀ i, IsLowerSet (K i)) (ha : SameOn ρ ω K)
    (hf : Local (keep A K) f) (hg : Local (keep A K) g)
    (he : block τ f =ᵐ[(ρ : Measure _)] block σ g) :
    block τ f =ᵐ[(ω : Measure _)] block σ g := by
  classical
  let b := Classical.choice (inferInstance : Nonempty X)
  let f' : I → Cell J X × (T × R) → ℝ := fun i z => f i (z.1,z.2.1)
  let g' : I → Cell J X × (T × R) → ℝ := fun i z => g i (z.1,z.2.2)
  have hf' : Local (keep A K) f' := by
    refine ⟨fun i => ?_,fun i z => hf.2 i _⟩
    let _ : MeasurableSpace (Cell J X) := field X (keep A K i)
    exact (hf.1 i).comp (measurable_id.prodMap measurable_fst)
  have hg' : Local (keep A K) g' := by
    refine ⟨fun i => ?_,fun i z => hg.2 i _⟩
    let _ : MeasurableSpace (Cell J X) := field X (keep A K i)
    exact (hg.1 i).comp (measurable_id.prodMap measurable_snd)
  have e₁ : block (τ.prod σ) (compress A b f') ∘ cut A = block τ f := by
    funext x
    rw [Function.comp_apply,compress_block b hf']
    exact (integral_fun_fst (μ := τ) (ν := σ) (fun t => ∏ i, f i (x,t))).trans (by simp [block])
  have e₂ : block (τ.prod σ) (compress A b g') ∘ cut A = block σ g := by
    funext x
    rw [Function.comp_apply,compress_block b hg']
    exact (integral_fun_snd (μ := τ) (ν := σ) (fun t => ∏ i, g i (x,t))).trans (by simp [block])
  rw [← e₁,← e₂] at he ⊢
  refine (cut_mp ω A).quasiMeasurePreserving.ae_eq_comp ?_
  refine Sections.hierarchical_transfer (hierarchy_cut h hl).strongRealization
    (kept_lower A hk) (kept_agree A ha) (compress_local b hf') (compress_local b hg') ?_
  rw [← (cut_mp ρ A).map_eq]
  exact (ae_map_iff (cut_meas A).aemeasurable (measurableSet_eq_fun
    (Sections.block_meas _ (compress_local b hf').meas)
    (Sections.block_meas _ (compress_local b hg').meas))).mpr he

variable [Countable J] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]

theorem Reduced.version (ha : Assumptions D q ρ ν K) (h : Reduced D q ρ ν K H A)
    (hl : IsLowerSet (A : Set J)) {f : I → Cell J X × T → ℝ}
    (hf : Local (keep A K) f) (hc : Conditional ρ A H (block τ f)) :
    Stationary D q ρ (block τ f) := by
  cases h with
  | @witness _ _ _ _ _ _ hg sr _ cr _ =>
    unfold Conditional at cr hc
    have he := cr.symm.trans hc
    have he' := version_transfer ha.ref hl ha.lower ha.refLaw hg hf he
    filter_upwards [sr, (inputs_mp (D := D) (q := q)).quasiMeasurePreserving.ae_eq_comp he,
        (outputs_mp (D := D) (q := q)).quasiMeasurePreserving.ae_eq_comp he'] with z hz h₁ h₂
    exact h₁.symm.trans (hz.trans h₂)

end Szemeredi.Moments.Grid
