module
public import Revision.VRel

/-! The two-graph test annihilates the vertical component of a closed relation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



variable {G K D : Type} [Group G] [TopologicalSpace G] [Group D] [Group K]
   [TopologicalSpace K] [T2Space K] [CompactSpace K] [IsTopologicalGroup K]
   {R : G → K → Prop}

theorem graph_link (hc : IsClosed {z : G × K | R z.1 z.2})
    (hm : ∀ a b p q, R a p → R b q → R (a*b) (p*q))
    {φ : D →* G} (h : ∀ d, ∃ p, R (φ d) p) {J : G}
    (hj : Lifting.Pairs φ J) : R J 1 := by
  choose f hf using h
  have hi (d : D) : R (φ d)⁻¹ (f d)⁻¹ := by
    apply reverse_link (fun g => hc.preimage (continuous_const (y:=g) |>.prodMk continuous_id))
      hm (hf d) (q:=f d⁻¹)
    rw [← map_inv]
    exact hf _
  by_contra hn
  obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp
    (hc.isOpen_compl.mem_nhds (x:=(J,1)) hn)
  obtain ⟨L,hl,M,hM,hm'⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.continuousAt (x:=((1:K),1)) (show V ∈ 𝓝 ((1:K)*1) by simpa using hv))
  obtain ⟨q,hq,c,hc'⟩ := Lifting.palette (inter_mem hl hM)
  obtain ⟨a,b,d,e,hab,hde,h'⟩ := hj U hu q hq (fun d => c (f d))
  have hw : f b*(f a)⁻¹*(f e*(f d)⁻¹) ∈ V :=
    hm' (a:=(_, _)) ⟨(hc' _ _ hab).1,(hc' _ _ hde).2⟩
  apply he (a:=(_, _)) ⟨h',hw⟩
  simp only [Set.mem_ofPred_eq,map_mul,map_inv]
  exact hm _ _ _ _ (hm _ _ _ _ (hf b) (hi a)) (hm _ _ _ _ (hf e) (hi d))

end Katznelson.Hull
end
