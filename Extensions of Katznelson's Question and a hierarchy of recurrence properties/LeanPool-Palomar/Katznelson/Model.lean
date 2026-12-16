module
public import Katznelson.Pointed

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open PathCover Subgroup

theorem affine_model (M : Nilrotation) (a : M.G) :
    ∃ (q : ℕ), 0 < q ∧ ∃ (D : Frame M) (v : D.G)
      (T : (D.G ⧸ D.lattice) ≃ₜ (D.G ⧸ D.lattice)),
      D.p v * D.b = a^q ∧ (∀ x : D.G, T x = (↑(v * D.φ x) : D.G ⧸ D.lattice)) ∧
      CircleTower D.n _ T := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : ProperSpace M.E := FiniteDimensional.proper ℝ M.E
  let : LocallyCompactSpace M.G := ChartedSpace.locallyCompactSpace M.E M.G
  let H := connectedComponentOfOne M.G
  have ho : IsOpen (H : Set M.G) := component_open M.E
  let : H.Normal := component_normal
  let : ConnectedSpace H := component_connected
  obtain ⟨q,hq,b,hb,hmem⟩ := power_mod_lattice H M.Γ ho a
  let : ChartedSpace M.E H := inferInstanceAs (ChartedSpace M.E (⟨H,ho⟩ : TopologicalSpace.Opens M.G))
  let : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace M.E H
  let : LocallyPathConnectedSpace H := ChartedSpace.locallyPathConnectedSpace M.E H
  let : PathConnectedSpace H := PathConnectedSpace.of_locallyPathConnectedSpace
  have h : SmallPaths H := chart_paths M.E
  let : T2Space (Cover H) := hausdorff h
  let : LocallyCompactSpace (Cover H) := locally_compact h
  let : Group.IsNilpotent (Cover H) := nilpotent h
  let Δ := M.Γ.subgroupOf H
  let : DiscreteTopology Δ := discrete_restriction H M.Γ
  let : CompactSpace (H ⧸ Δ) := compact_restriction H M.Γ ho
  let p := H.subtype.comp (π H)
  have hi' : IsLocalHomeomorph H.subtype := ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hp : IsLocalHomeomorph p := hi'.comp (π_local h)
  let : DiscreteTopology (M.Γ.comap p) := discrete_comap _ _ hp
  let : CompactSpace (Cover H ⧸ M.Γ.comap p) :=
    compact_comap Δ _ (π_cont H) (π_open h) (π_onto H)
  obtain ⟨R⟩ := lift_roots p hp (lie_roots M)
  have hi := Malcev.global_inj (contract_cover h) R
  obtain ⟨φ,hφ,he⟩ := lift_conj H b
  obtain ⟨u,hu⟩ := π_onto H ⟨a^q*b⁻¹,hmem⟩
  obtain ⟨D,v,T,hv,hT,ht⟩ := connected_frame (M := M) p hp R hi b hb φ hφ he u
  refine ⟨q,hq,D,v,T,hv.trans ?_,hT,ht⟩
  rw [show p u = a^q*b⁻¹ from congrArg Subtype.val hu,inv_mul_cancel_right]

end Katznelson.Flag
end
