module

public import NilBohr.ComponentsDefs
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# The lattice on an open normal subgroup

An open normal subgroup H of G gives an open embedding of H/(H ∩ Γ)
in G/Γ. Its image is the fibre over the identity in G/(HΓ), which is
discrete, hence finite by compactness of G/Γ. No normality assumption
on the lattice is involved.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set Function Topology Subgroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H Γ : Subgroup G)

omit [IsTopologicalGroup G] in
theorem discrete_restriction [DiscreteTopology Γ] : DiscreteTopology (Γ.subgroupOf H) := by
  let p : (Γ.subgroupOf H) → Γ := fun x => ⟨x.val.val, x.property⟩
  have hp : Continuous p := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hinj : Injective p := by
    intro x y he
    have e := congrArg (fun z : Γ => z.val) he
    exact Subtype.ext (Subtype.ext e)
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  rw [show ({x} : Set (Γ.subgroupOf H)) = p ⁻¹' {p x} from Set.ext fun _ => hinj.eq_iff.symm]
  exact (isOpen_discrete _).preimage hp

/-- The map on cosets induced by inclusion. -/
def incl : H ⧸ Γ.subgroupOf H → G ⧸ Γ :=
  Quotient.map' (fun x : H => x.val) (by
    intro x y h
    have he := QuotientGroup.leftRel_apply.mp h
    exact QuotientGroup.leftRel_apply.mpr he)

omit [IsTopologicalGroup G] in
theorem incl_cont : Continuous (incl H Γ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)

theorem incl_open_embedding (ho : IsOpen (H : Set G)) : IsOpenEmbedding (incl H Γ) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (incl_cont _ _)
  · intro x y he
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
    change (x.val : G ⧸ Γ) = (y.val : G ⧸ Γ) at he
    have he' := QuotientGroup.eq.mp he
    exact QuotientGroup.eq.mpr he'
  · intro A hA
    let p : H → H ⧸ Γ.subgroupOf H := QuotientGroup.mk
    have hs : Surjective p := QuotientGroup.mk_surjective
    have he : incl H Γ '' A =
        (QuotientGroup.mk : G → G ⧸ Γ) '' (Subtype.val '' (p ⁻¹' A)) := by
      rw [Set.image_image]
      change _ = (incl H Γ ∘ p) '' (p ⁻¹' A)
      rw [Set.image_comp, Set.image_preimage_eq _ hs]
    rw [he]
    exact QuotientGroup.isOpenMap_coe _
      (ho.isOpenEmbedding_subtypeVal.isOpenMap _ (hA.preimage QuotientGroup.continuous_mk))

variable [H.Normal]

theorem incl_closed (ho : IsOpen (H : Set G)) : IsClosed (range (incl H Γ)) := by
  have he : (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' range (incl H Γ) =
      ((H ⊔ Γ : Subgroup G) : Set G) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
      change (y.val : G ⧸ Γ) = (x : G ⧸ Γ) at hy
      exact mem_sup_of_normal_left.mpr
        ⟨y.val,y.property,y.val⁻¹ * x,QuotientGroup.eq.mp hy,mul_inv_cancel_left _ _⟩
    · intro hx
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup_of_normal_left.mp hx
      refine ⟨((⟨y,hy⟩ : H) : H ⧸ Γ.subgroupOf H),?_⟩
      change (y : G ⧸ Γ) = ((y*z : G) : G ⧸ Γ)
      exact QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using hz)
  rw [← (QuotientGroup.isQuotientMap_mk Γ).isClosed_preimage, he]
  exact Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_left ho)

variable [CompactSpace (G ⧸ Γ)]

theorem compact_restriction (ho : IsOpen (H : Set G)) : CompactSpace (H ⧸ Γ.subgroupOf H) := by
  rw [← isCompact_univ_iff, (incl_open_embedding H Γ ho).isEmbedding.isCompact_iff,
    Set.image_univ]
  exact (incl_closed H Γ ho).isCompact

/-- Some positive power lands in H modulo Γ, since the image of G/Γ
in the discrete space G/(HΓ) is finite. -/
theorem power_mod_lattice (ho : IsOpen (H : Set G)) (a : G) :
    ∃ q : ℕ, 0 < q ∧ ∃ b ∈ Γ, a ^ q * b⁻¹ ∈ H := by
  let J := H ⊔ Γ
  let p : G ⧸ Γ → G ⧸ J := Subgroup.quotientMapOfLE le_sup_right
  have hp : Continuous p :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
  have hs : Surjective p := by
    intro y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(g : G ⧸ Γ),rfl⟩
  let : DiscreteTopology (G ⧸ J) :=
    QuotientGroup.discreteTopology (Subgroup.isOpen_mono le_sup_left ho)
  let : CompactSpace (G ⧸ J) := isCompact_univ_iff.mp (by
    simpa only [Set.image_univ,hs.range_eq] using isCompact_univ.image hp)
  let : Finite (G ⧸ J) := finite_of_compact_of_discrete
  obtain ⟨m,n,hmn,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ => ((a ^ i : G) : G ⧸ J)) (fun _ => mem_univ _)
  have hn : a ^ (n-m) ∈ J := by
    have hpow : a ^ n = a ^ m * a ^ (n-m) := by rw [← pow_add, Nat.add_sub_of_le hmn.le]
    have he' := QuotientGroup.eq.mp he
    rwa [hpow,inv_mul_cancel_left] at he'
  obtain ⟨x,hx,b,hb,hxb⟩ := mem_sup_of_normal_left.mp hn
  exact ⟨n-m,Nat.sub_pos_of_lt hmn,b,hb,by rw [← hxb, mul_inv_cancel_right]; exact hx⟩

end NilBohr.NilSystems.Components
