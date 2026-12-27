module
public import Revision.XKOpen

/-! Hausdorff quotients obtained by collapsing a compact subgroup central in a known Hausdorff quotient. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G L : Type} [Group G] [TopologicalSpace G] [Right G] [CompactSpace G]
    [Group L] [TopologicalSpace L] [Right L] [CompactSpace L] [T2Space L]

theorem haus (H : Subgroup G) (hc : IsClosed (H : Set G))
    (f : G →* L) (hf : Continuous f) (hs : Surjective f) (hk : f.ker ≤ H)
    (hm : ∀ a ∈ H, ∀ g, Commute (f a) (f g)) : T2Space (G ⧸ H) := by
  let K := H.map f
  have hz : ∀ a ∈ K, ∀ g, Commute a g := by
    rintro _ ⟨a,ha,rfl⟩ b
    obtain ⟨g,rfl⟩ := hs b
    exact hm a ha g
  have ha : IsClosed (K : Set L) := (hc.isCompact.image hf).isClosed
  have : CompactSpace K := isCompact_iff_compactSpace.mp ha.isCompact
  let B := Set.range (fun p : K × L => (p.2,p.1.val*p.2))
  have hb : IsClosed B := (isCompact_range
    (continuous_snd.prodMk (joint K ha hz))).isClosed
  rw [t2Space_iff_of_isOpenQuotientMap (quotient_open H)]
  convert hb.preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd)) using 1
  ext ⟨a,b⟩
  change (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b ↔ (f a,f b) ∈ B
  rw [QuotientGroup.eq]
  constructor
  · intro h
    refine ⟨(⟨f (a⁻¹*b),⟨_,h,rfl⟩⟩,f a),Prod.ext rfl ?_⟩
    change f (a⁻¹*b)*f a = f b
    rw [(hm _ h a).eq,← map_mul,mul_inv_cancel_left]
  rintro ⟨⟨k,y⟩,h⟩
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  change y = f a at h₁
  obtain ⟨u,hu,hh⟩ := k.property
  change k.val * y = f b at h₂
  rw [h₁,← hh,(hm _ hu a).eq] at h₂
  have hx : u⁻¹*(a⁻¹*b) ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_inv,← h₂,inv_mul_cancel_left,inv_mul_cancel]
  exact (H.mul_mem_cancel_left (H.inv_mem hu)).mp (hk hx)


end Katznelson.RightGroup
end
