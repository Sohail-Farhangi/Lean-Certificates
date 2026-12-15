module

public import NilBohr.NilSystems
public import Mathlib.Topology.IsLocalHomeomorph

/-! # Lie groups from local charts on an open subgroup

A locally homeomorphic homomorphism supplies coordinates near the
identity. Translating gives charts everywhere, even on the other
components. Smooth lifts of the ambient conjugations suffice for
multiplication and inversion to be smooth in these charts.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open scoped ContDiff Manifold Topology

variable {G H E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Group G] [IsTopologicalGroup G] in
private theorem contDiffAt_of_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : OpenPartialHomeomorph G E) {φ : F → G} {ψ : F → E} {x : F}
    (hd : ContDiff ℝ ∞ ψ) (h : ∀ t, φ t = u.symm (ψ t)) (hx : ψ x ∈ u.target) :
    ContDiffAt ℝ ∞ (fun t => u (φ t)) x := by
  apply hd.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hd.continuous.continuousAt.preimage_mem_nhds (u.open_target.mem_nhds hx)]
    with t ht
  rw [h, u.right_inv ht]

theorem lie_of_open (p : H →* G) (hp : IsLocalHomeomorph p) (e : H ≃ₜ E)
    (hm : ContDiff ℝ ∞ (fun x : E × E => e (e.symm x.1 * e.symm x.2)))
    (hi : ContDiff ℝ ∞ (fun x : E => e (e.symm x)⁻¹))
    (hc : ∀ g : G, ∃ c : H →* H, (∀ x, p (c x) = g * p x * g⁻¹) ∧
      ContDiff ℝ ∞ (fun x => e (c (e.symm x)))) :
    ∃ _ : ChartedSpace E G, LieGroup 𝓘(ℝ, E) ∞ G := by
  have hp' (a : G) : IsLocalHomeomorph (fun x : E => a * p (e.symm x)) :=
    (Homeomorph.mulLeft a).isLocalHomeomorph.comp (hp.comp e.symm.isLocalHomeomorph)
  let u (a : G) := (hp' a).localInverseAt (e 1)
  have hu (a : G) (x : E) : (u a).symm x = a * p (e.symm x) :=
    congrFun ((hp' a).localInverseAt_symm _) x
  have ht (a : G) : e 1 ∈ (u a).target := (hp' a).self_mem_localInverseAt_target
  have hs (a : G) : a ∈ (u a).source := by
    simpa only [hu,e.symm_apply_apply,map_one,mul_one] using (u a).map_target (ht a)
  have h0 (a : G) : u a a = e 1 := by
    simpa only [hu,e.symm_apply_apply,map_one,mul_one] using (u a).right_inv (ht a)
  let charts : ChartedSpace E G :=
    { atlas := Set.range u
      chartAt := u
      mem_chart_source := hs
      chart_mem_atlas := fun a => ⟨a,rfl⟩ }
  refine ⟨charts,?_⟩
  have manif : IsManifold 𝓘(ℝ, E) ∞ G := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ x hx
    have hx' : (u a).symm x ∈ (u b).source := hx.1.2
    let z := u b ((u a).symm x)
    let w := e.symm z * (e.symm x)⁻¹
    have hw : b * p w = a := by
      have hz := (u b).left_inv hx'
      change (u b).symm z = _ at hz
      rw [hu,hu] at hz
      unfold w
      rw [map_mul, map_inv, ← mul_assoc, hz, mul_inv_cancel_right]
    have hd : ContDiff ℝ ∞ (fun t : E => e (w * e.symm t)) := by
      have h' : ContDiff ℝ ∞ (fun t : E => e (e.symm (e w) * e.symm t)) :=
        hm.comp ((contDiff_const (c := e w)).prodMk (contDiff_id (E := E)))
      simpa only [e.symm_apply_apply] using h'
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun t => u b ((u a).symm t)) x
    refine contDiffAt_of_lift (u b) hd ?_ ?_
    · intro t
      rw [hu,hu,e.symm_apply_apply,map_mul,← mul_assoc,hw]
    · simpa only [w,inv_mul_cancel_right,e.apply_symm_apply] using (u b).map_source hx'
  have prod : ContMDiffMul 𝓘(ℝ, E) ∞ G := by
    constructor
    rintro ⟨a,b⟩
    refine contMDiffAt_iff.mpr ⟨continuous_mul.continuousAt, ?_⟩
    apply ContDiffAt.contDiffWithinAt
    change ContDiffAt ℝ ∞ (fun t : E × E => u (a*b) ((u a).symm t.1 * (u b).symm t.2))
      (u a a, u b b)
    obtain ⟨c,hc',hcD⟩ := hc b⁻¹
    have hd : ContDiff ℝ ∞ (fun t : E × E => e (c (e.symm t.1) * e.symm t.2)) := by
      have h' : ContDiff ℝ ∞ (fun t : E × E => e (e.symm (e (c (e.symm t.1))) * e.symm t.2)) :=
        hm.comp ((hcD.comp (contDiff_fst (F := E))).prodMk contDiff_snd)
      simpa only [e.symm_apply_apply] using h'
    refine contDiffAt_of_lift (u (a*b)) hd ?_ ?_
    · intro t
      rw [hu,hu,hu,e.symm_apply_apply,map_mul,hc',inv_inv]
      group
    · simpa only [h0,e.symm_apply_apply,map_one,mul_one] using ht (a*b)
  constructor
  intro a
  refine contMDiffAt_iff.mpr ⟨continuous_inv.continuousAt, ?_⟩
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun t => u a⁻¹ ((u a).symm t)⁻¹) (u a a)
  obtain ⟨c,hc',hcD⟩ := hc a
  have hd : ContDiff ℝ ∞ (fun t : E => e (c (e.symm t)⁻¹)) := by
    have h' : ContDiff ℝ ∞ (fun t : E => e (c (e.symm (e (e.symm t)⁻¹)))) := hcD.comp hi
    simpa only [e.symm_apply_apply] using h'
  refine contDiffAt_of_lift (u a⁻¹) hd ?_ ?_
  · intro t
    rw [hu,hu,e.symm_apply_apply,hc',map_inv]
    group
  · simpa only [h0,e.symm_apply_apply,inv_one,map_one] using ht a⁻¹

end NilBohr.Malcev
