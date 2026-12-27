module
public import Revision.UReach

/-! Compatible images and products of configuration limits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Ultra} {A : ℤ → Set X} {B : ℤ → Set Y}

theorem reach_prod : reach p (fun t => A t ×ˢ B t) = reach p A ×ˢ reach p B := by
  ext x
  constructor
  · intro h
    constructor
    · intro U hU
      filter_upwards [h _ (continuous_fst.continuousAt hU)] with t ⟨y,hy,hu⟩
      exact ⟨y.1,hy.1,hu⟩
    intro U hU
    filter_upwards [h _ (continuous_snd.continuousAt hU)] with t ⟨y,hy,hu⟩
    exact ⟨y.2,hy.2,hu⟩
  rintro ⟨h₁,h₂⟩ U hU
  obtain ⟨V,hV,W,hW,he⟩ := mem_nhds_prod_iff.mp hU
  filter_upwards [h₁ V hV,h₂ W hW] with t ⟨y,hy,hv⟩ ⟨z,hz,hw⟩
  exact ⟨(y,z),⟨hy,hz⟩,he ⟨hv,hw⟩⟩

theorem reach_map [CompactSpace X] [CompactSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    reach p (fun t => f '' A t) = f '' reach p A := by
  ext y
  constructor
  · intro h
    by_contra hh
    have hc := (reach_closed p A).isCompact.image hf
    obtain ⟨U,hu,ho,he⟩ := exists_mem_nhds_isClosed_subset (hc.isClosed.isOpen_compl.mem_nhds hh)
    have ha := tight ((ho.preimage hf).isCompact)
      (fun x hx hx' => he hx (Set.mem_image_of_mem _ hx'))
    obtain ⟨t,⟨_,⟨x,hx,rfl⟩,ht⟩,hb⟩ := ((h U hu).and ha).exists
    exact hb x ht hx
  rintro ⟨x,hx,rfl⟩ U hU
  filter_upwards [hx _ (hf.continuousAt hU)] with t ⟨y,hy,hu⟩
  exact ⟨f y,Set.mem_image_of_mem _ hy,hu⟩

end Katznelson.Lifting
end
