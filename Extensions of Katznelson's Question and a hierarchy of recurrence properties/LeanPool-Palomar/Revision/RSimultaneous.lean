module
public import Revision.RGoodCell

/-! Removal of the richness hypothesis by a measurable gauge in a compact matrix group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] (ρ : Curves.Model K E)

open RegisterAction
variable {G D' : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D']
  {T : G} {φ : D' →* G} (C : Corner T Z φ)
variable [ProperSpace E]
include C ρ in
theorem simultaneous (hZ : Z.Ergodic) {J : G} (h : Selects φ J) {U : Set G} (hu : U ∈ 𝓝 J)
    {W : Set ℤ} (hw : W ∈ around) (l : ℤ) {B : Set Z.Y} (hb : Z.Pos B)
    {F : Set Time} (hf : F.Finite) (hs : ∀ f ∈ F, IntegralCentered f)
    {V : Set K} (hv : V ∈ 𝓝 1) :
    ∃ t : ℤ, l < t ∧ t ∈ W ∧ T^t ∈ U ∧ ∃ Y, Z.Pos Y ∧
      ∀ z ∈ Y, z ∈ B ∧ ∀ f ∈ F, Z.R (f t) z ∈ B ∧ p.c (f t) z ∈ V := by
  obtain ⟨H,hc,b,hb',α,he⟩ := p.matrix_reduction ρ hZ
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨B',hB',hB,W',hw',hl⟩ := local_cell b hb' hb hv
  obtain ⟨B'',hB'',hsub,he'⟩ := refine_event hB' (ae_all_iff.mpr he)
  have hh : ((↑) : H → K) ⁻¹' W' ∈ 𝓝 1 :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hw'
  obtain ⟨t,ht,ht',ht'',A,ha,hA⟩ := α.simultaneous C (submodel ρ H) h hu hw l hB'' hf hs hh
  refine ⟨t,ht,ht',ht'',A,ha,fun z hz => ⟨hB (hsub (hA z hz).1),fun f hff => ?_⟩⟩
  obtain ⟨h1,h2⟩ := (hA z hz).2 f hff
  refine ⟨hB (hsub h1),?_⟩
  have hp := hl _ (hsub (hA z hz).1) _ (hsub h1) (α.C (f t) z) h2
  simpa only [he' z (hA z hz).1 (f t),twisted,← mul_assoc,mul_inv_cancel,one_mul,
    mul_inv_cancel_right] using hp

end Raw
end Reduction

end Katznelson.Lifting
end
