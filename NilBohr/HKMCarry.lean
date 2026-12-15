module

public import NilBohr.HKMSmallLift
public import NilBohr.HKMVerticalQuotient
public import NilBohr.HKMExtension

/-! # Lifting small groups of symmetries commuting with the transformation

For a sufficiently small lifted subgroup the commutator with time
belongs to the compact central group. Its powers remain uniformly
small because they are commutators of powers of the lift. The central
Lie group has no small subgroups, so the commutator vanishes.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace Motions
open scoped commutatorElement

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
    {d m : ℕ} {T : X ≃ₜ X} {H : FiniteOrder T d} {R : Y ≃ₜ Y} {π : X → Y}

omit [Nonempty X] in
theorem free_of_commute (g : Motions H) (hg : g * time H = time H * g)
    (x : X) (hx : g x = x) : g = 1 := by
  apply Motions.ext
  have he : Semiconj g T T := fun z => congrArg (fun k : Motions H => k z) hg
  exact minimal_image_subset H.minimal id continuous_id {z | g z = z}
    (isClosed_eq g.cont continuous_id) x (fun n => (he.iterate_right n x).trans (by rw [hx]; rfl))

namespace TopFactor

variable (P : TopFactor H R π) (J : FiniteOrder R m)

omit [Nonempty X] [Nonempty Y] in
theorem proj_time : P.project J (time H) = time J := by
  apply Motions.ext
  intro y
  obtain ⟨x,rfl⟩ := P.onto y
  rw [P.project_apply]
  exact P.intertwine _

omit [Nonempty Y] in
theorem commute_near (h : LieFiber H) :
    ∃ U ∈ 𝓝 (1 : Motions H), ∀ g : Motions H, (∀ n : ℕ, g^n ∈ U) →
      P.project J g * time J = time J * P.project J g → g * time H = time H * g := by
  obtain ⟨ι,_,⟨L⟩⟩ := h
  obtain ⟨W,hw,hn⟩ := L.nss
  let t := time H
  let D := fun g : Motions H => ⁅g,t⁆
  have hc : Continuous D := by
    simp only [D,commutatorElement_def]
    fun_prop
  have ht : Tendsto D (𝓝 1) (𝓝 1) := hc.tendsto' _ _ (commutatorElement_one_left _)
  refine ⟨_,inter_mem (ht.eventually (P.project_local J L)) (ht.eventually
    (displacement H W hw)),?_⟩
  intro g hg he
  have hk : P.project J (D g) = 1 := by
    rw [show D g = ⁅g,time H⁆ from rfl,map_commutatorElement,P.proj_time J,
      commutatorElement_eq_one_iff_mul_comm]
    exact he
  obtain ⟨a,ha⟩ := (show P.project J (D g) = 1 → ∃ a, central H a = D g by
    simpa only [pow_one,mem_ofPred_eq] using (hg 1).1) hk
  have hcomm : Commute g ⁅g,t⁆ := by
    change Commute g (D g)
    rw [← ha]
    exact (central_comm _ _).symm
  have hz : a.toAdd = 0 := by
    apply hn
    intro n
    have hpow : D (g^n) = central H (a^n) := by
      rw [map_pow,ha]
      exact (hcomm.commutatorElement_pow_left _).symm
    apply (hg n).2 (Classical.arbitrary X)
    rw [hpow,central_apply]
    rfl
  apply commutatorElement_eq_one_iff_mul_comm.mp
  change D g = 1
  rw [← ha,show a = 1 from congrArg Multiplicative.ofAdd hz,map_one]

omit [Nonempty Y] in
theorem carry (h : LieFiber H) (W : Set (Motions H)) (hw : W ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (1 : Motions J), ∀ B : Subgroup (Motions J), IsCompact (B : Set (Motions J)) →
      (B : Set (Motions J)) ⊆ U → (∀ g ∈ B, g * time J = time J * g) →
      ∃ C : Subgroup (Motions H), IsCompact (C : Set (Motions H)) ∧
        (C : Set (Motions H)) ⊆ W ∧ (∀ g ∈ C, g * time H = time H * g) ∧
        (∀ g ∈ C, P.project J g ∈ B) ∧ (∀ g ∈ B, ∃ a ∈ C, P.project J a = g) ∧
        ∀ g ∈ C, P.project J g = 1 → g = 1 := by
  obtain ⟨V,hv,ht⟩ := P.commute_near J h
  obtain ⟨ι,_,⟨L⟩⟩ := h
  obtain ⟨c⟩ := (P.extension J L).coordinates
  obtain ⟨U,hu,hl⟩ := c.small_lift _ (inter_mem hw hv)
  refine ⟨U,hu,?_⟩
  intro B hb hs he
  obtain ⟨l,hc,hp,hw'⟩ := hl B hb hs
  let : CompactSpace B := isCompact_iff_compactSpace.mp hb
  refine ⟨l.range,isCompact_range hc,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact (hw' b).1
  · rintro _ ⟨b,rfl⟩
    apply ht
    · intro n
      rw [← map_pow]
      exact (hw' _).2
    · rw [hp]
      exact he _ b.property
  · rintro _ ⟨b,rfl⟩
    rw [hp]
    exact b.property
  · intro g hg
    exact ⟨_,⟨⟨g,hg⟩,rfl⟩,hp _⟩
  · rintro _ ⟨b,rfl⟩ h
    rw [hp] at h
    rw [show b = 1 from Subtype.ext h,map_one]

end TopFactor
end NilBohr.HKM
