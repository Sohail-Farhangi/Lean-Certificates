module

public import NilBohr.HKMKernel
public import NilBohr.ComponentsExtensionDefs

/-!
# The local extension of translation groups

On a small open set a motion can be normalized by its displacement at a
single point. The normalized motion depends only on its projection. It
therefore defines a continuous local section of the open homomorphism.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions

theorem section_from_normalization {G Q : Type} [TopologicalSpace G] [TopologicalSpace Q]
    [One G] [One Q] (p : G → Q) (hp : IsOpenMap p) (h1 : p 1 = 1) (r : G → G)
    (hr : Continuous r) (h0 : r 1 = 1) (he : ∀ g, p (r g) = p g)
    (hl : ∀ᶠ z in 𝓝 ((1 : G), (1 : G)), p z.1 = p z.2 → r z.1 = r z.2) :
    ∃ s : Q → G, s 1 = 1 ∧ ∃ W ∈ 𝓝 (1 : Q), ContinuousOn s W ∧ ∀ x ∈ W, p (s x) = x := by
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp hl
  let U := interior (A ∩ B)
  have hu : (1 : G) ∈ U := mem_interior_iff_mem_nhds.mpr (inter_mem hA hB)
  let s := fun x => r (Classical.epsilon (fun g => g ∈ U ∧ p g = x))
  have hs (g) (hg : g ∈ U) : s (p g) = r g := by
    have hv := Classical.epsilon_spec (show ∃ z, z ∈ U ∧ p z = p g from ⟨g,hg,rfl⟩)
    exact h (show (_,g) ∈ A ×ˢ B from ⟨(interior_subset hv.1).1,(interior_subset hg).2⟩) hv.2
  have hsub : ∀ x ∈ p '' U, p (s x) = x := by
    rintro _ ⟨g,hg,rfl⟩
    rw [hs _ hg,he]
  refine ⟨s,h1 ▸ (hs 1 hu).trans h0,p '' U,(hp _ isOpen_interior).mem_nhds ⟨1,hu,h1⟩,?_,hsub⟩
  rintro _ ⟨g,hg,rfl⟩
  apply ContinuousAt.continuousWithinAt
  intro S hS
  rw [hs g hg] at hS
  have hmem := hp.image_mem_nhds (inter_mem (isOpen_interior.mem_nhds hg)
    (hr.continuousAt.preimage_mem_nhds hS))
  apply mem_of_superset hmem
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  rw [mem_preimage,hs _ hz]
  exact hz'

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d m : ℕ}
    {T : X ≃ₜ X} {H : FiniteOrder T d} {R : Y ≃ₜ Y} {π : X → Y}
    {ι : Type} [Fintype ι]

namespace TopFactor

variable (P : TopFactor H R π) (J : FiniteOrder R m)

theorem extension (L : LocalChart (FiberGroup H) ι) :
    LocalExtension L (P.project J) (central H) := by
  refine ⟨P.project_cont J,P.project_open J L,central_cont H,central_inj H,
    P.project_central J,central_comm,P.project_local J L,?_⟩
  obtain ⟨f,hf,U,hU,hu,W,hW,hcoord⟩ := local_coordinates L
  let x := Classical.arbitrary X
  let a := fun g : Motions H => L.q (f (x,g x))
  let r := fun g : Motions H => central H (Multiplicative.ofAdd (-a g)) * g
  have hval : Continuous (fun g : Motions H => (x,g x)) :=
    continuous_const.prodMk (eval_cont.comp (continuous_id.prodMk continuous_const))
  have ha : Continuous a := L.continuous.comp (f.continuous.comp hval)
  have hr : Continuous r := ((central_cont H).comp ha.neg).mul continuous_id
  have hr1 : r 1 = 1 := by
    have ha1 : a 1 = 0 := by simp [a,hf]
    simp [r,ha1]
  have he (g) : P.project J (r g) = P.project J g := by
    rw [show r g = _ from rfl,map_mul,P.project_central,one_mul]
  refine section_from_normalization (P.project J) (P.project_open J L) (map_one _) r hr hr1 he ?_
  have hc : Continuous (fun p : Motions H × Motions H => p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have ht : Tendsto (fun p : Motions H × Motions H => p.1 * p.2⁻¹) (𝓝 (1,1)) (𝓝 1) := by
    simpa using hc.tendsto ((1 : Motions H),1)
  have hval' : ∀ᶠ g : Motions H in 𝓝 1, (x,g x) ∈ U :=
    hval.continuousAt (hU.mem_nhds (hu x))
  filter_upwards [ht.eventually (P.project_local J L),ht.eventually (displacement H W hW),
    (continuous_fst.tendsto ((1 : Motions H),(1 : Motions H))).eventually hval',
    (continuous_snd.tendsto ((1 : Motions H),(1 : Motions H))).eventually hval'] with p hk hd h₁ h₂
  intro heq
  obtain ⟨b,hb⟩ := hk (by rw [map_mul,map_inv,heq,mul_inv_cancel])
  have hbg : central H b * p.2 = p.1 := by rw [hb,inv_mul_cancel_right]
  have hbW : b.toAdd ∈ W := hd x b.toAdd (by rw [← hb,central_apply])
  have he' : p.1 x = act b.toAdd (p.2 x) :=
    congrArg (fun g : Motions H => g x) hbg.symm
  have hsum : a p.1 = a p.2 + b.toAdd := hcoord x _ _ h₂ h₁ _ hbW he'
  change central H (Multiplicative.ofAdd (-a p.1)) * p.1 =
    central H (Multiplicative.ofAdd (-a p.2)) * p.2
  rw [hsum,← hbg,← mul_assoc,← map_mul]
  congr 2
  apply Multiplicative.toAdd.injective
  simp

end TopFactor

end NilBohr.HKM
