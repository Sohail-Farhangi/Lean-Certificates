module
public import Revision.UFLimit

/-! Deriving the cyclic condition in Lemma 16.2(2) from phase placement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open TopologicalSpace

variable {G : Type} [Group G] [TopologicalSpace G] [FirstCountableTopology G] {T : G}

theorem cyclic_of_place (h : Place T T) : Cyclic T := by
  intro Q _ _ _ _ _ _ k
  have hc : MapClusterPt (T,(1:Q)) atTop (fun n : ℕ => (T^n,k^n)) := by
    rw [mapClusterPt_atTop_iff_forall_mem_closure]
    intro l
    apply mem_closure_iff_nhds.mpr
    intro W hw
    obtain ⟨U,hu,V,hv,he⟩ := mem_nhds_prod_iff.mp hw
    have hn : ∀ᶠ t in around, k^t ∈ V :=
      nearly k hv (show IntegralCentered (fun i => i) from Centered.var)
    obtain ⟨n,hl,ht,hk⟩ := h.phase_hit hu l (P:=fun t => k^t ∈ V) hn
    rw [zpow_natCast] at hk
    exact ⟨_,he (a:=(T^n,k^n)) ⟨ht,hk⟩,n,hl.le,rfl⟩
  obtain ⟨n,hn,ha⟩ := hc.tendsto_subseq
  exact ⟨n,hn,(continuous_fst.tendsto _).comp ha,(continuous_snd.tendsto _).comp ha⟩

end Katznelson.Lifting
end
