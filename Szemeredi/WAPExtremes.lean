module
public import Szemeredi.WAPCommutation
public import Szemeredi.Density

/-! # Vanishing lower WAP content for either orientation of thickness -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable

theorem RelWeakCompact.value_nonpos {S I : Type*} [TopologicalSpace S]
    {v : I → S →ᵇ ℝ} (hv : RelWeakCompact v) (m : Mean S) {c : ℝ}
    (hconst : ∀ i, m.M (v i) = c) (h : ∀ F : Finset S, ∃ i, ∀ s ∈ F, v i s ≤ 0) :
    c ≤ 0 := by
  classical
  choose i hi using h
  let p := Ultrafilter.of (atTop : Filter (Finset S))
  let g := fun F => weak (v (i F))
  have hl : (↑(p.map g) : Filter _) ≤ 𝓟 (closure (range fun j => weak (v j))) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact Eventually.of_forall fun F => subset_closure (mem_range_self (i F))
  obtain ⟨w,_,hw⟩ := IsCompact.ultrafilter_le_nhds hv _ hl
  rw [Ultrafilter.coe_map] at hw
  have he (L : (S →ᵇ ℝ) →L[ℝ] ℝ) :
      Tendsto (fun F => L (v (i F))) p (𝓝 (L (unweak w))) :=
    (weak_eval L).continuousAt.tendsto.comp (show Tendsto g p (𝓝 w) from hw)
  have hn (s : S) : unweak w s ≤ 0 := by
    apply le_of_tendsto (he (BoundedContinuousFunction.evalCLM ℝ s))
    have hs : ∀ᶠ F : Finset S in p, {s} ≤ F :=
      (eventually_ge_atTop {s}).filter_mono (Ultrafilter.of_le _)
    filter_upwards [hs] with F hF
    exact hi F s (hF (Finset.mem_singleton_self s))
  let L := m.M.mkContinuous 1 fun f => by rw [one_mul,Real.norm_eq_abs]; exact m.bound f
  have ht : Tendsto (fun F => m.M (v (i F))) p (𝓝 (m.M (unweak w))) := he L
  simp_rw [hconst] at ht
  rw [← tendsto_nhds_unique ht tendsto_const_nhds]
  exact (m.mono _ 0 hn).trans_eq (map_zero _)

namespace WAPMean
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S] [Countable S]
  {m : WAPMean S} {B : Set S}

theorem lower_zero_left (hm : m.Invariant)
    (h : ∀ F : Finset S, ∃ t, ∀ s ∈ F, t*s ∈ Bᶜ) : m.lower B = 0 := by
  apply le_antisymm _ (bounds hm B).1
  obtain ⟨p,hp,hp'⟩ := extend_invariant hm
  rw [lower_eq hp']
  refine csSup_le ⟨_,_,wap_const 0,ind_nonneg _,rfl⟩ ?_
  rintro _ ⟨f,hf,hb,rfl⟩
  refine RelWeakCompact.value_nonpos hf.weak_left p (fun i => (hp f hf i).1) ?_
  intro F
  obtain ⟨t,ht⟩ := h F
  refine ⟨t,fun s hs => (hb (t*s)).trans ?_⟩
  have hts : t*s ∉ B := ht s hs
  simp [ind_apply,hts]

theorem lower_zero_right (hm : m.Invariant) (h : RightThick Bᶜ) : m.lower B = 0 := by
  obtain ⟨p,hp,hp'⟩ := extend_invariant hm
  rw [lower_eq hp']
  exact lowerWAP_zero p hp B ((dmp_one_iff _).mpr h)

end WAPMean
end Szemeredi.Amenable
