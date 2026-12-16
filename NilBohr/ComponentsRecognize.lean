module

public import NilBohr.ComponentsRoots
public import NilBohr.ComponentsTrap
public import NilBohr.MalcevCoordinates
public import NilBohr.MalcevLie
public import NilBohr.MalcevLoops

/-!
# Lie recognition from a contracting local square root and a lattice

Work on the path cover of the identity component. A contracting local
square root lifts there, and its global uniqueness follows by lifting
loops. A cocompact discrete subgroup gives Euclidean coordinates with
smooth product, inversion and continuous endomorphisms. Every conjugation
in the original group lifts to a continuous endomorphism of the cover.
Consequently the local chart at the identity defines a Lie structure on
the entire group, even when the group is disconnected.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Filter Function Set Topology TopologicalSpace PathCover
open scoped Topology Manifold ContDiff unitInterval

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem LocalRoots.restrict [LocallyCompactSpace G] [T2Space G] (R : LocalRoots G)
    (V : Set G) (hv : V ∈ 𝓝 (1 : G)) : ∃ S : LocalRoots G, S.U ⊆ V := by
  obtain ⟨K,hk,_,hu,hs,hm⟩ := R.trap V hv
  exact ⟨{
    U := interior K
    s := R.s
    ho := isOpen_interior
    h1 := mem_interior_iff_mem_nhds.mpr hk
    cont := R.cont.mono (interior_subset.trans hu)
    maps := fun _ hx => hm (interior_subset hx)
    sq := fun _ hx => R.sq _ (hu (interior_subset hx))
    inj := R.inj.mono (interior_subset.trans hu)
    shrink := fun W hw => (R.shrink W hw).mono fun _ hn _ hx => hn (hu (interior_subset hx))
  },interior_subset.trans hs⟩

namespace PathCover

variable [IsTopologicalGroup H]

/-- Lift an endomorphism to the cover by composing it with paths. -/
theorem lift_endo (u : H →* H) (hu : Continuous u) :
    ∃ c : Cover H →* Cover H, Continuous c ∧ ∀ x, π H (c x) = u (π H x) := by
  let U : C(H,H) := ⟨u,hu⟩
  let a : paths H →* paths H :=
    { toFun := fun f => ⟨U.comp f.val,show u (f.val 0) = 1 by
        rw [show f.val 0 = 1 from f.property,map_one]⟩
      map_one' := Subtype.ext (ContinuousMap.ext (fun _ => map_one u))
      map_mul' := fun f g => Subtype.ext (ContinuousMap.ext fun t => map_mul u (f.val t) (g.val t)) }
  have ha : Continuous a := by
    have hc : Continuous (fun f : paths H => U.comp f.val) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact hu.comp (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd))
    exact hc.subtype_mk _
  let b := (QuotientGroup.mk' (nullLoops H)).comp a
  have hb : nullLoops H ≤ b.ker := by
    rintro x ⟨F,h0,h1,ht,ht'⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨U.comp F,?_,?_,?_,?_⟩
    · intro t
      exact congrArg u (h0 t)
    · intro t
      exact (congrArg u (h1 t)).trans (map_one u)
    · intro t
      exact (congrArg u (ht t)).trans (map_one u)
    · intro t
      exact (congrArg u (ht' t)).trans (map_one u)
  let c := QuotientGroup.lift _ b hb
  have hc : Continuous c := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp ha)
  refine ⟨c,hc,?_⟩
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
  rfl

end PathCover

variable [IsTopologicalGroup G]

theorem lift_conj (H : Subgroup G) [H.Normal] (g : G) :
    ∃ c : Cover H →* Cover H, Continuous c ∧
      ∀ x, (π H (c x)).val = g * (π H x).val * g⁻¹ := by
  let u : H →* H :=
    { toFun := fun x => ⟨g*x.val*g⁻¹,Subgroup.Normal.conj_mem _ x.property g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        change g * (x.val*y.val) * g⁻¹ = (g * x.val * g⁻¹) * (g * y.val * g⁻¹)
        group) }
  have hc : Continuous u :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  obtain ⟨c,hc,he⟩ := lift_endo u hc
  exact ⟨c,hc,fun x => congrArg Subtype.val (he x)⟩

/-- Construct a real Lie structure with the given topology. The initial
chart need only be topological. -/
theorem recognize [T2Space G] [Group.IsNilpotent G]
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
    (R : LocalRoots G) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
      (_ : ChartedSpace F G), LieGroup 𝓘(ℝ, F) ∞ G := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let H := Subgroup.connectedComponentOfOne G
  have ho : IsOpen (H : Set G) := component_open E
  let : H.Normal := component_normal
  let : ConnectedSpace H := component_connected
  let : ChartedSpace E H := inferInstanceAs (ChartedSpace E (⟨H,ho⟩ : Opens G))
  let : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace E H
  let : LocallyPathConnectedSpace H := ChartedSpace.locallyPathConnectedSpace E H
  let : PathConnectedSpace H := PathConnectedSpace.of_locallyPathConnectedSpace
  let Δ := Γ.subgroupOf H
  let : DiscreteTopology Δ := discrete_restriction H Γ
  let : CompactSpace (H ⧸ Δ) := compact_restriction H Γ ho
  have h : SmallPaths H := chart_paths E
  let : T2Space (Cover H) := hausdorff h
  let : LocallyCompactSpace (Cover H) := locally_compact h
  let : Group.IsNilpotent (Cover H) := nilpotent h
  let : DiscreteTopology (Δ.comap (π H)) := discrete_comap _ _ (π_local h)
  let : CompactSpace (Cover H ⧸ Δ.comap (π H)) :=
    compact_comap Δ _ (π_cont H) (π_open h) (π_onto H)
  let p := H.subtype.comp (π H)
  have hi' : IsLocalHomeomorph H.subtype := ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hp : IsLocalHomeomorph p := hi'.comp (π_local h)
  obtain ⟨S⟩ := lift_roots p hp R.restrict
  have hi := Malcev.global_inj (contract_cover h) S
  obtain ⟨F,_,_,_,e,hm,hv,hc⟩ := Malcev.has_coordinates (Δ.comap (π H)) S hi
  refine ⟨F,inferInstance,inferInstance,inferInstance,Malcev.lie_of_open p hp e hm hv ?_⟩
  intro g
  obtain ⟨c,hc',he⟩ := lift_conj H g
  exact ⟨c,he,hc c hc'⟩

end NilBohr.NilSystems.Components
