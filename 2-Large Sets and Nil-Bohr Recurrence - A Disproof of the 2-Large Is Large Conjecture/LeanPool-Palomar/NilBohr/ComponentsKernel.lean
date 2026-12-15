module

public import NilBohr.ComponentsFlow
public import NilBohr.ComponentsExtension
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Splitting off a real coordinate from a nilpotent lattice

A nonzero continuous real homomorphism admits a continuous homomorphic
section: it is nonzero on some small one-parameter subgroup, then we
rescale the latter. The kernel inherits the contracting square root and
is connected as a retract. On the lattice, integrality bounds the number
of translates needed for a compact system of representatives.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set Filter Function Topology
open scoped Topology Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {f : G →* Multiplicative ℝ}

namespace Split

theorem flow_section [ConnectedSpace G] [LocallyCompactSpace G] [T2Space G]
    (hf : Continuous f) (hne : ∃ a, f a ≠ 1) (R : LocalRoots G) :
    ∃ σ : Multiplicative ℝ →* G, Continuous σ ∧ ∀ t, f (σ t) = t := by
  obtain ⟨W,hw,hw'⟩ := R.one_parameter
  have hex : ∃ x ∈ W, f x ≠ 1 := by
    by_contra! h
    have ho : IsOpen (f.ker : Set G) := f.ker.isOpen_of_mem_nhds (g := 1)
      (mem_of_superset hw h)
    have hc : IsClopen (f.ker : Set G) := ⟨f.ker.isClosed_of_isOpen ho,ho⟩
    have ht := hc.eq_univ ⟨1,f.ker.one_mem⟩
    obtain ⟨x,hx⟩ := hne
    exact hx (show x ∈ (f.ker : Set G) by rw [ht]; trivial)
  obtain ⟨x,hx,hn⟩ := hex
  obtain ⟨φ,hφ,he⟩ := hw' x hx
  let q : ℝ →+ ℝ :=
    { toFun := fun t => (f (φ (Multiplicative.ofAdd t))).toAdd
      map_zero' := by simp
      map_add' := fun t u => by simp }
  have hq : Continuous q := hf.comp hφ
  have hq1 : q 1 ≠ 0 := by
    change (f (φ (Multiplicative.ofAdd 1))).toAdd ≠ 0
    rw [he]
    exact hn
  let d : Multiplicative ℝ →* Multiplicative ℝ :=
    { toFun := fun t => Multiplicative.ofAdd (t.toAdd / q 1)
      map_one' := by simp
      map_mul' := fun t u => by simp [add_div] }
  have hd : Continuous d := (continuous_id : Continuous (id : ℝ → ℝ)).div_const _
  refine ⟨φ.comp d,hφ.comp hd,?_⟩
  intro t
  have hs := map_real_smul q hq (t.toAdd / q 1) 1
  rw [smul_eq_mul,mul_one,smul_eq_mul,div_mul_cancel₀ _ hq1] at hs
  exact hs

variable {σ : Multiplicative ℝ →* G}

def project (hs : ∀ t, f (σ t) = t) (x : G) : f.ker :=
  ⟨(σ (f x))⁻¹ * x, by rw [MonoidHom.mem_ker,map_mul,map_inv,hs,inv_mul_cancel]⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem project_id (hs : ∀ t, f (σ t) = t) (x : f.ker) : project hs x.val = x := by
  apply Subtype.ext
  change (σ (f x.val))⁻¹ * x.val = x.val
  rw [show f x.val = 1 from x.property,map_one,inv_one,one_mul]

theorem project_cont (hf : Continuous f) (hc : Continuous σ) (hs : ∀ t, f (σ t) = t) :
    Continuous (project hs) :=
  ((hc.comp hf).inv.mul continuous_id).subtype_mk _

theorem kernel_roots (hf : Continuous f) (hc : Continuous σ) (hs : ∀ t, f (σ t) = t)
    (R : LocalRoots G) : Nonempty (LocalRoots f.ker) := by
  let U := (Subtype.val : f.ker → G) ⁻¹' R.U
  let s (x : f.ker) := project hs (R.s x.val)
  have he (x : f.ker) (hx : x ∈ U) : (s x).val = R.s x.val := by
    have hmem : R.s x.val ∈ f.ker := by
      have h := congrArg f (R.sq _ hx)
      rw [map_mul,show f x.val = 1 from x.property] at h
      have h' := congrArg Multiplicative.toAdd h
      rw [toAdd_mul,toAdd_one] at h'
      change (f (R.s x.val)).toAdd = 0
      linarith
    exact congrArg Subtype.val (project_id hs ⟨_,hmem⟩)
  have hm : MapsTo s U U := by
    intro x hx
    change (s x).val ∈ R.U
    rw [he x hx]
    exact R.maps hx
  have hi (x : f.ker) (hx : x ∈ U) (n : ℕ) : (s^[n] x).val = R.s^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',he _ (hm.iterate n hx),ih]
  refine ⟨{
    U := U
    s := s
    ho := R.ho.preimage continuous_subtype_val
    h1 := R.h1
    cont := (project_cont hf hc hs).comp_continuousOn
      (R.cont.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
    maps := hm
    sq := ?_
    inj := ?_
    shrink := ?_
  }⟩
  · intro x hx
    apply Subtype.ext
    change (s x).val * (s x).val = x.val
    rw [he _ hx,R.sq _ hx]
  · intro x hx y hy he
    exact Subtype.ext (R.inj hx hy (congrArg Subtype.val he))
  · intro V hv
    obtain ⟨W,hw,hv'⟩ := (mem_nhds_subtype _ _ _).mp hv
    filter_upwards [R.shrink W hw] with n hn
    intro x hx
    apply hv'
    change (s^[n] x).val ∈ W
    rw [hi _ hx]
    exact hn hx

variable {Γ : Subgroup G} {p : Γ →* Multiplicative ℤ}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem kernel_equiv (he : ∀ a : Γ, (f a.val).toAdd = ((p a).toAdd : ℝ)) :
    Nonempty (p.ker ≃* Γ.subgroupOf f.ker) := by
  have hm (a : Γ) : a ∈ p.ker ↔ a.val ∈ f.ker := by
    change (p a).toAdd = 0 ↔ (f a.val).toAdd = 0
    rw [he,Int.cast_eq_zero]
  refine ⟨{
    toFun := fun a => ⟨⟨a.val.val,(hm a.val).mp a.property⟩,a.val.property⟩
    invFun := fun a => ⟨⟨a.val.val,a.property⟩,(hm _).mpr a.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
  }⟩

theorem compact_kernel [LocallyCompactSpace G] [CompactSpace (G ⧸ Γ)]
    (hp : Surjective p) (hf : Continuous f) (he : ∀ a : Γ, (f a.val).toAdd = ((p a).toAdd : ℝ))
    (hc : Continuous σ) (hs : ∀ t, f (σ t) = t) :
    CompactSpace (f.ker ⧸ Γ.subgroupOf f.ker) := by
  obtain ⟨K,hk,_,hcov⟩ := covering_set Γ
  have hcont : Continuous (fun x : G => |(f x).toAdd|) := (show Continuous
    (fun x : G => (f x).toAdd) from hf).abs
  obtain ⟨C,hC⟩ := hk.bddAbove_image hcont.continuousOn
  choose g hg using (fun i : ℤ => hp (Multiplicative.ofAdd i))
  let S := Icc (-⌈C⌉) ⌈C⌉
  let D := (fun i => (g i).val) '' S
  have hd : IsCompact D := ((Set.finite_Icc _ _).image _).isCompact
  let q : f.ker → f.ker ⧸ Γ.subgroupOf f.ker := QuotientGroup.mk
  have hfull : (q ∘ project hs) '' (K*D) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨u,hu,b,hb,hx⟩ := hcov x.val
    let a : Γ := ⟨b,hb⟩
    let i := (p a).toAdd
    have heq : (f u).toAdd + (i : ℝ) = 0 := by
      rw [show (i : ℝ) = (f b).toAdd from (he a).symm,← toAdd_mul,← map_mul,hx]
      exact congrArg Multiplicative.toAdd (show f x.val = 1 from x.property)
    have hi : i ∈ S := by
      have hle : |(f u).toAdd| ≤ C := hC ⟨u,interior_subset hu,rfl⟩
      have hl := abs_le.mp (hle.trans (Int.le_ceil C))
      constructor
      · exact_mod_cast (show -((⌈C⌉ : ℤ) : ℝ) ≤ (i:ℝ) by linarith)
      · exact_mod_cast (show (i:ℝ) ≤ ((⌈C⌉ : ℤ) : ℝ) by linarith)
    have hm : u * (g i).val ∈ f.ker := by
      change (f (u * (g i).val)).toAdd = 0
      rw [map_mul,toAdd_mul,he,hg]
      exact heq
    let z : f.ker := ⟨u * (g i).val,hm⟩
    refine ⟨z.val,mul_mem_mul (interior_subset hu) (show (g i).val ∈ D from ⟨i,hi,rfl⟩),?_⟩
    rw [comp_apply,project_id]
    apply QuotientGroup.eq.mpr
    change (u * (g i).val)⁻¹ * x.val ∈ Γ
    rw [← hx,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact Γ.mul_mem (Γ.inv_mem (g i).property) hb
  rw [← isCompact_univ_iff,← hfull]
  exact (hk.mul hd).image (QuotientGroup.continuous_mk.comp (project_cont hf hc hs))

end Split

open Split

theorem kernel [ConnectedSpace G] [LocallyCompactSpace G] [T2Space G]
    (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] (p : Γ →* Multiplicative ℤ) (hp : Surjective p)
    (f : G →* Multiplicative ℝ) (hf : Continuous f) (he : ∀ a : Γ, (f a.val).toAdd = ((p a).toAdd : ℝ))
    (R : LocalRoots G) :
    ∃ σ : Multiplicative ℝ →* G, Continuous σ ∧ (∀ t, f (σ t) = t) ∧ ConnectedSpace f.ker ∧
      LocallyCompactSpace f.ker ∧ CompactSpace (f.ker ⧸ Γ.subgroupOf f.ker) ∧
      Nonempty (LocalRoots f.ker) ∧ Nonempty (p.ker ≃* Γ.subgroupOf f.ker) := by
  obtain ⟨a,ha⟩ := hp (Multiplicative.ofAdd 1)
  have hn : f a.val ≠ 1 := by
    change (f a.val).toAdd ≠ 0
    rw [he,ha]
    simp
  obtain ⟨σ,hc,hs⟩ := flow_section hf ⟨a.val,hn⟩ R
  have hsur : Surjective (project hs) := fun x => ⟨x.val,project_id hs x⟩
  have hclosed : IsClosed (f.ker : Set G) := isClosed_eq hf continuous_const
  exact ⟨σ,hc,hs,hsur.connectedSpace (project_cont hf hc hs),hclosed.locallyCompactSpace,
    compact_kernel hp hf he hc hs,kernel_roots hf hc hs R,kernel_equiv he⟩

end NilBohr.NilSystems.Components
