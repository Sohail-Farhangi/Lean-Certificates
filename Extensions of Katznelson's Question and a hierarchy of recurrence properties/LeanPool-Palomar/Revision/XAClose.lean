module
public import Revision.XAOrbit

/-! An oriented near-repetition in a compact group requires neither metrizability nor sequential compactness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {B : Type} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B]
theorem oriented (u : ℕ → B) (z : B) {U : Set B} (ho : IsOpen U) (hz : z ∈ U) :
    ∃ n m : ℕ, n < m ∧ u m - u n + z ∈ U := by
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace (Filter.map u atTop)
  have hh := mapClusterPt_iff_frequently.mp (show MapClusterPt x atTop u from hx)
  have h1 : {y | x - y + z ∈ U} ∈ 𝓝 x :=
    (ho.preimage (show Continuous (fun y => x - y + z) by fun_prop)).mem_nhds
      (by simpa using hz)
  obtain ⟨n,hn⟩ := (hh _ h1).exists
  have h2 : {y | y - u n + z ∈ U} ∈ 𝓝 x :=
    (ho.preimage (show Continuous (fun y => y - u n + z) by fun_prop)).mem_nhds hn
  obtain ⟨m,hm,hgt⟩ := ((hh _ h2).and_eventually (eventually_gt_atTop n)).exists
  exact ⟨n,m,hgt,hm⟩


end Katznelson.Additive
end
