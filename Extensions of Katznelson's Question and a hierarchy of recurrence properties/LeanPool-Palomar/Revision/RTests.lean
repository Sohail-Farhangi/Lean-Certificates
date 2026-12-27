module
public import Revision.RShared

/-! A finite list distinguishes subgroups of full tangent dimension. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open Curves NormedSpace
variable {K E : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  (ρ : Model K E)

theorem tests (H : Subgroup K) (hc : IsClosed (H : Set K)) :
    ∃ F : Finset H, ∀ J : Subgroup K, ∀ hd : IsClosed (J : Set K),
      (matrices ρ H hc).tangent ≤ (matrices ρ J hd).tangent →
      ∀ L : Subgroup K, J ≤ L → L ≤ H → (∀ f ∈ F, f.val ∈ L → f.val ∈ J) → L ≤ J := by
  obtain ⟨U,hu,hs⟩ := shared ρ H hc
  obtain ⟨V,hv,ho,he⟩ := mem_nhds_iff.mp hu
  let W := fun f : H => {y : K | f.val⁻¹*y ∈ V}
  have hw (f : H) : IsOpen (W f) := ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨F,hF⟩ := hc.isCompact.elim_finite_subcover W hw (by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,by simpa [W] using he⟩)
  refine ⟨F,fun J hd hi L hj hl h x hx => ?_⟩
  obtain ⟨f,hf,hfx⟩ := Set.mem_iUnion₂.mp (hF (hl hx))
  have hv' : f.val⁻¹*x ∈ J := hs J hd hi _ (hv hfx) (H.mul_mem (H.inv_mem f.property) (hl hx))
  by_cases hJ : f.val ∈ L
  · simpa using J.mul_mem (h f hf hJ) hv'
  · exact False.elim (hJ (by simpa using L.mul_mem hx (L.inv_mem (hj hv'))))

end Reduction

end Katznelson.Lifting
end
