module

public import NilBohr.ComponentsMean
public import NilBohr.ComponentsLattice
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# Extending homomorphisms of uniform lattices to the real line

A section with relatively compact image gives an equivariant function
on the group, with bounded increments uniformly over compact sets.
The nilpotent averaging argument then produces an additive extension
with the same bounds. Local boundedness implies continuity.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set Filter Function
open scoped Topology Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Increments

theorem cont_of_bdd (f : G →* Multiplicative ℝ) {K : Set G} (hk : K ∈ 𝓝 (1 : G))
    (C : ℝ) (hb : ∀ x ∈ K, |(f x).toAdd| ≤ C) : Continuous f := by
  apply continuous_of_tendsto_nhds_one f
  change Tendsto (fun x => (f x).toAdd) (𝓝 1) (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  have hu := (div_lt_iff₀ he).mp hn
  have hc : Continuous (fun x : G => x^n) := continuous_id.pow n
  have hp : ∀ᶠ x in 𝓝 (1 : G), x^n ∈ K :=
    hc.continuousAt (by simpa using hk)
  filter_upwards [hp] with x hx
  rw [Real.dist_eq,sub_zero]
  have hl := hb _ hx
  rw [map_pow,toAdd_pow,nsmul_eq_mul,abs_mul,Nat.abs_cast] at hl
  by_contra! h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))) (hl.trans_lt hu)

variable [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ]

theorem bounded_section {K : Set G} (hk : IsCompact K) (p : Γ → ℝ)
    (hp : ∀ a b, p (a*b) = p a + p b) (a : G → Γ)
    (ha : ∀ x : G, x*(a x).val⁻¹ ∈ K) (D : Set G) (hd : IsCompact D) :
    ∃ C : ℝ, ∀ x ∈ D, ∀ y : G, |p (a (x*y)) - p (a y)| ≤ C := by
  let E := K⁻¹ * (D*K)
  have he : IsCompact E := hk.inv.mul (hd.mul hk)
  have hi : IsDiscrete (Γ : Set G) := ⟨inferInstanceAs (DiscreteTopology Γ)⟩
  have hf : (E ∩ (Γ : Set G)).Finite :=
    (he.inter_right Subgroup.isClosed_of_discreteTopology).finite (hi.mono inter_subset_right)
  let S := (Subtype.val : Γ → G) ⁻¹' (E ∩ (Γ : Set G))
  have hs : S.Finite := hf.preimage Subtype.val_injective.injOn
  obtain ⟨C,hc⟩ := (hs.image (fun b => |p b|)).bddAbove
  refine ⟨C,?_⟩
  intro x hx y
  let b := a (x*y) * (a y)⁻¹
  have hb : b ∈ S := by
    refine ⟨?_,b.property⟩
    have he' : b.val = (x*y * (a (x*y)).val⁻¹)⁻¹ * (x * (y*(a y).val⁻¹)) := by
      change (a (x*y)).val * (a y).val⁻¹ = _
      group
    rw [he']
    exact mul_mem_mul (inv_mem_inv.mpr (ha _)) (mul_mem_mul hx (ha _))
  have hx' : p b = p (a (x*y)) - p (a y) := by
    have he' := hp b (a y)
    rw [show b*a y = a (x*y) from inv_mul_cancel_right _ _] at he'
    exact eq_sub_of_add_eq he'.symm
  exact hc ⟨b,hb,congrArg abs hx'⟩

omit [IsTopologicalGroup G] [T2Space G] [DiscreteTopology Γ] in
theorem section_coords {K : Set G}
    (hcov : ∀ x : G, ∃ u ∈ interior K, ∃ b ∈ Γ, u * b = x) :
    ∃ a : G → Γ, (∀ x : G, x*(a x).val⁻¹ ∈ K) ∧
      ∀ b : Γ, ∀ x, a (x*b.val) = a x * b := by
  have he (q : G ⧸ Γ) : ∃ u ∈ K, (u : G ⧸ Γ) = q := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨u,hu,b,hb,rfl⟩ := hcov x
    exact ⟨u,interior_subset hu,QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hb)⟩
  choose u hu he using he
  let a (x : G) : Γ := ⟨(u (x : G ⧸ Γ))⁻¹ * x,QuotientGroup.eq.mp (he _)⟩
  refine ⟨a,?_,?_⟩
  · intro x
    change x * ((u (x : G ⧸ Γ))⁻¹ * x)⁻¹ ∈ K
    rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]
    exact hu _
  · intro b x
    have hq : (x : G ⧸ Γ) = (↑(x*b.val) : G ⧸ Γ) :=
      QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact b.property)
    apply Subtype.ext
    change (u (↑(x*b.val) : G ⧸ Γ))⁻¹ * (x*b.val) = ((u (x : G ⧸ Γ))⁻¹*x) * b.val
    rw [← hq,mul_assoc]

end Increments

open Increments

/-- Extend a homomorphism of a uniform lattice into the additive
integers to a continuous real homomorphism of the whole nilpotent
group. The construction works without connectedness. -/
theorem extend_lattice [T2Space G] [LocallyCompactSpace G] [Group.IsNilpotent G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] (p : Γ →* Multiplicative ℤ) :
    ∃ f : G →* Multiplicative ℝ, Continuous f ∧ ∀ a : Γ, (f a.val).toAdd = ((p a).toAdd : ℝ) := by
  classical
  let q (a : Γ) := ((p a).toAdd : ℝ)
  have hq (a b : Γ) : q (a*b) = q a + q b := by
    simp [q]
  obtain ⟨K,hk,h1,hcov⟩ := covering_set Γ
  obtain ⟨a,ha,he⟩ := section_coords Γ hcov
  let F (x : G) := q (a x) - q (a 1)
  have h0 : F 1 = 0 := sub_self _
  have hF (b : Γ) (x : G) : F (x*b.val) = F x + q b := by
    unfold F
    rw [he,hq]
    ring
  obtain ⟨C,hc⟩ := bounded_section Γ hk q hq a ha K hk
  choose B hb using fun x : G =>
    bounded_section Γ hk q hq a ha {x} isCompact_singleton
  let D (x : G) := if x ∈ K then C else B x
  have hd : Bound F D := by
    intro x y
    unfold F D
    rw [sub_sub_sub_cancel_right]
    split
    · exact hc x ‹_› y
    · exact hb x x rfl y
  obtain ⟨f,hb',hf,he'⟩ := additive hd h0 hF
  have hzero : f 1 = 0 := by
    have hi := hf 1 1
    rw [mul_one] at hi
    linarith
  let g : G →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (f x)
      map_one' := by rw [hzero]; rfl
      map_mul' := fun x y => by rw [hf]; rfl }
  refine ⟨g,cont_of_bdd g (mem_interior_iff_mem_nhds.mp h1) C ?_,he'⟩
  intro x hx
  exact (hb' x).trans (le_of_eq (ite_eq_left hx))

end NilBohr.NilSystems.Components
