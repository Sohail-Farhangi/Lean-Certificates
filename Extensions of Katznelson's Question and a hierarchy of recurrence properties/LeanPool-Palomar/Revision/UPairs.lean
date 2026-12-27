module
public import Revision.USelect

/-! Both selection mechanisms in (16.8), using ordinary homomorphisms on a common group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {G D : Type} [Group G] [TopologicalSpace G] [Group D]

theorem Pairs.selects {φ : D →* G} {J : G} (h : Pairs φ J) : Selects φ J := by
  intro H Q _ _ _ _ _ _ _ π hπ ψ U hu V hv
  obtain ⟨A,ha,B,hb,he⟩ := mem_nhds_prod_iff.mp
    (continuous_mul.continuousAt (x:=((1:Q),1)) (show V ∈ 𝓝 ((1:Q)*1) by simpa using hv))
  obtain ⟨q,hq,c,hc⟩ := palette (inter_mem ha hb)
  choose r hr using hπ
  obtain ⟨a,b,d,e,hab,hde,hh⟩ := h U hu q hq (fun x => c (ψ (r x)))
  refine ⟨r b*(r a)⁻¹*(r e*(r d)⁻¹),?_,?_⟩
  · simpa only [map_mul,map_inv,hr] using hh
  simp only [map_mul,map_inv]
  exact he (a:=(_, _)) ⟨(hc _ _ hab).1,(hc _ _ hde).2⟩

def Cyclic (T : G) := ∀ {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q]
    [IsTopologicalGroup Q] [T2Space Q] [SecondCountableTopology Q] (k : Q),
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => T^n i) atTop (𝓝 T) ∧
      Tendsto (fun i => k^n i) atTop (𝓝 1)

theorem Cyclic.selects [IsTopologicalGroup G] (φ : D →* G) {d : D} (h : Cyclic (φ d))
    (a : ℤ) : Selects φ (φ d ^ a) := by
  intro H Q _ _ _ _ _ _ _ π hπ ψ U hu V hv
  obtain ⟨b,hb⟩ := hπ d
  obtain ⟨n,_,ht,hk⟩ := h (ψ b)
  have hs : Tendsto (fun i => (ψ b ^ n i)^a) atTop (𝓝 1) := by
    simpa using hk.zpow a
  obtain ⟨i,hi,hj⟩ := (((ht.zpow a).eventually (eventually_mem_set.mpr hu)).and
    (hs.eventually (eventually_mem_set.mpr hv))).exists
  exact ⟨(b^n i)^a,by simpa only [map_zpow,map_pow,hb] using hi,
    by simpa only [map_zpow,map_pow] using hj⟩

end Katznelson.Lifting
end
