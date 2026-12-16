module

public import NilBohr.ComponentsLattice
public import NilBohr.ComponentsContraction
public import NilBohr.ComponentsLie
public import NilBohr.ComponentsLift
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A simply connected covering group for a connected nilrotation

The path-cover construction passes the lattice back to a discrete,
cocompact and finitely generated subgroup. Polynomial sequences lift
through the endpoint homomorphism. Thus arithmetic convergence on the
cover implies the connected polynomial return statement.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set Function Topology Filter Arithmetic PathCover
open scoped Topology Manifold ContDiff

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- The natural map between the two coset spaces. -/
def cosetMap (Γ : Subgroup G) (p : H →* G) : H ⧸ Γ.comap p → G ⧸ Γ :=
  Quotient.map' p (by
    intro x y h
    have he := QuotientGroup.leftRel_apply.mp h
    change p (x⁻¹ * y) ∈ Γ at he
    rw [map_mul,map_inv] at he
    exact QuotientGroup.leftRel_apply.mpr he)

theorem coset_cont (Γ : Subgroup G) (p : H →* G) (hc : Continuous p) :
    Continuous (cosetMap Γ p) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp hc)

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem coset_inj (Γ : Subgroup G) (p : H →* G) : Injective (cosetMap Γ p) := by
  intro x y h
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
  change (p x : G ⧸ Γ) = (p y : G ⧸ Γ) at h
  apply QuotientGroup.eq.mpr
  change p _ ∈ Γ
  rw [map_mul,map_inv]
  exact QuotientGroup.eq.mp h

omit [TopologicalSpace G] [TopologicalSpace H] in
theorem coset_surj (Γ : Subgroup G) (p : H →* G) (hs : Surjective p) :
    Surjective (cosetMap Γ p) := by
  intro y
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨x,rfl⟩ := hs y
  exact ⟨(x : H ⧸ Γ.comap p), rfl⟩

theorem compact_comap [IsTopologicalGroup G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)]
    (p : H →* G) (hc : Continuous p) (ho : IsOpenMap p) (hs : Surjective p) :
    CompactSpace (H ⧸ Γ.comap p) := by
  have he : IsOpenEmbedding (cosetMap Γ p) := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap (coset_cont Γ p hc) (coset_inj Γ p)
    intro U hu
    let q : H → H ⧸ Γ.comap p := QuotientGroup.mk
    have eq : cosetMap Γ p '' U = (QuotientGroup.mk : G → G ⧸ Γ) '' (p '' (q ⁻¹' U)) := by
      rw [Set.image_image]
      change _ = (cosetMap Γ p ∘ q) '' (q ⁻¹' U)
      rw [Set.image_comp,Set.image_preimage_eq _ QuotientGroup.mk_surjective]
    rw [eq]
    exact QuotientGroup.isOpenMap_coe _ (ho _ (hu.preimage QuotientGroup.continuous_mk))
  rw [← isCompact_univ_iff,he.isEmbedding.isCompact_iff,Set.image_univ,
    (coset_surj Γ p hs).range_eq]
  exact isCompact_univ

theorem discrete_comap (Γ : Subgroup G) [DiscreteTopology Γ] (p : H →* G)
    (hl : IsLocalHomeomorph p) : DiscreteTopology (Γ.comap p) := by
  have hΓ : IsDiscrete (Γ : Set G) := ⟨inferInstanceAs (DiscreteTopology Γ)⟩
  have he : p '' (Γ.comap p : Set H) ⊆ (Γ : Set G) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  exact (hl.isLocalHomeomorphOn.isDiscrete_of_image (hΓ.mono he)).1

/-- The universal path cover, including the relevant topological,
algebraic and lattice data. -/
theorem cover (M : Nilrotation) [ConnectedSpace M.G] :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : T2Space H) (_ : LocallyCompactSpace H) (_ : Group.IsNilpotent H)
      (_ : PathConnectedSpace H) (_ : LocallyPathConnectedSpace H) (p : H →* M.G),
      LoopsContract H ∧ Continuous p ∧ IsOpenMap p ∧ Surjective p ∧
      DiscreteTopology (M.Γ.comap p) ∧ CompactSpace (H ⧸ M.Γ.comap p) ∧ (M.Γ.comap p).FG := by
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : ProperSpace M.E := FiniteDimensional.proper ℝ M.E
  let : LocallyCompactSpace M.G := ChartedSpace.locallyCompactSpace M.E M.G
  let : LocallyPathConnectedSpace M.G := ChartedSpace.locallyPathConnectedSpace M.E M.G
  let : PathConnectedSpace M.G := PathConnectedSpace.of_locallyPathConnectedSpace
  have h : SmallPaths M.G := chart_paths M.E
  let : T2Space (Cover M.G) := hausdorff h
  let : LocallyCompactSpace (Cover M.G) := locally_compact h
  let : LocallyPathConnectedSpace (Cover M.G) := locally_path_connected h
  let : DiscreteTopology (M.Γ.comap (π M.G)) := discrete_comap _ _ (π_local h)
  let : CompactSpace (Cover M.G ⧸ M.Γ.comap (π M.G)) :=
    compact_comap M.Γ _ (π_cont M.G) (π_open h) (π_onto M.G)
  exact ⟨Cover M.G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    nilpotent h,inferInstance,inferInstance,π M.G,contract_cover h,π_cont M.G,π_open h,
    π_onto M.G,inferInstance,inferInstance,lattice_fg _⟩

end NilBohr.NilSystems.Components
