module

public import NilBohr.HKMShortTest

/-!
# Lifting a translation through the top structure group

The projection has kernel RP of order d−1. Any sufficiently small
continuous lift of a translation on this quotient admits a small
vertical correction to an actual nilspace translation. No invertibility
or equivariance of the original lift is needed.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d : ℕ}
    {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} {φ : X → X} {g : Y ≃ₜ Y}

theorem project_cube (hf : FactorMap T R π) (v : V n X) (hv : v ∈ Q T (Fin n)) :
    π ∘ v ∈ Q R (Fin n) := by
  have hc : Continuous (fun u : V n X => π ∘ u) :=
    continuous_pi fun _ => hf.cont.comp (continuous_apply _)
  refine MapsTo.closure ?_ hc hv
  rintro _ ⟨w,x,rfl⟩
  exact ⟨w,π x,funext fun _ => semiconj_zpow hf.intertwine _ _⟩

variable [CompactSpace X] [T2Space X] [Nonempty X] [T2Space Y]

/-- A quotient identifying exactly the top structure group orbits. -/
structure TopFactor (H : FiniteOrder T d) (R : Y ≃ₜ Y) (π : X → Y) : Prop
    extends FactorMap T R π where
  kernel : ∀ x y, π x = π y ↔ Face.Rel T d x y

namespace TopFactor

variable {H : FiniteOrder T d} (P : TopFactor H R π)

include P

omit [CompactSpace X] [T2Space X] [Nonempty X] [T2Space Y] in
theorem act_proj (a : FiberGroup H) (x : X) : π (act a x) = π x :=
  (P.kernel _ _).mpr (a.toMul.same x)

omit [Nonempty X] [T2Space Y] in
theorem fiber {x y : X} (h : π y = π x) : ∃ a : FiberGroup H, act a x = y :=
  ⟨Additive.ofMul (Vertical.move H ((P.kernel _ _).mp h)),Vertical.move_self H _⟩

theorem isLift (ht : ShortTest R d g) (he : Semiconj π φ g) : IsLift H φ := by
  intro v hv
  have h : π ∘ graphCube φ v ∈ Q R (Fin (d+1)) := by
    have heq : π ∘ graphCube φ v = stack (π ∘ v) (g ∘ (π ∘ v)) := by
      funext s
      by_cases hs : 0 ∈ s <;> simp [graphCube,stack,hs,he.eq]
    rw [heq]
    exact (adjacent_iff _ _ _).mp (ht _ (project_cube P.toFactorMap v hv))
  obtain ⟨u,hu,hπ⟩ := lift_cube P.toFactorMap _ h
  exact (repairable_iff H _).mpr ⟨u,hu,fun s => (P.kernel _ _).mp (hπ s)⟩

omit [Nonempty X] [T2Space Y] in
theorem bijective (ht : ShortTest T d φ) (he : Semiconj π φ g) : Bijective φ := by
  constructor
  · intro x y h
    have hh := g.injective ((he x).symm.trans ((congrArg π h).trans (he y)))
    obtain ⟨a,rfl⟩ := P.fiber hh
    have ha : a = 0 := act_free ((ht.vertical a y).symm.trans h)
    rw [ha,act_zero]
  · intro y
    obtain ⟨x,hx⟩ := P.onto (g.symm (π y))
    obtain ⟨a,ha⟩ := P.fiber (show π y = π (φ x) by rw [he,hx,g.apply_symm_apply])
    exact ⟨act a x,(ht.vertical a x).trans ha⟩

theorem cube_in_fiber (v : V d X) (hv : π ∘ v ∈ Q R (Fin d)) : v ∈ Q T (Fin d) := by
  obtain ⟨u,hu,hπ⟩ := lift_cube P.toFactorMap _ hv
  have h (s) : ∃ a : FiberGroup H, act a (u s) = v s := P.fiber (hπ s).symm
  choose β hβ using h
  exact (show modify β u = v from funext hβ) ▸ modify_any β hu

theorem translation_lift {ψ : X ≃ₜ X} (ht : ShortTest T d ψ)
    (hg : ShortTest R d g.symm) (he : Semiconj π ψ g) :
    Translation (dynamical T H.minimal d H.order) ψ := by
  apply translation_of_tests H _ ht
  intro v hv
  have hπ : π ∘ (ψ.symm ∘ v) = g.symm ∘ (π ∘ v) := by
    funext s
    apply g.injective
    rw [comp_apply,comp_apply,← he,ψ.apply_symm_apply,comp_apply,g.apply_symm_apply]
    rfl
  have h := hg _ (project_cube P.toFactorMap v hv)
  have hq : ψ.symm ∘ v ∈ Q T (Fin d) :=
    P.cube_in_fiber _ (hπ.symm ▸ adjacent_right h)
  have hp := (ht _ hq).swap
  rwa [show (ψ : X → X) ∘ (ψ.symm ∘ v) = v from funext fun _ => ψ.apply_symm_apply _] at hp


/-- Small continuous lifts have small vertical corrections to true
translations. The same neighborhood works for every quotient translation. -/
theorem lift {ι : Type} [Fintype ι] (L : LocalChart (FiberGroup H) ι)
    (U : Set (FiberGroup H)) (hU : U ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (ContinuousMap.id X), ∀ φ ∈ V, ∀ g : Y ≃ₜ Y, ShortTest R d g →
      ShortTest R d g.symm → Semiconj π φ g →
      ∃ ψ : X ≃ₜ X, Translation (dynamical T H.minimal d H.order) ψ ∧ Semiconj π ψ g ∧
        ∃ f : X → FiberGroup H, Continuous f ∧ (∀ x, f x ∈ U) ∧
          ∀ x, ψ x = act (f x) (φ x) := by
  obtain ⟨V,hV,h⟩ := correct_lift L U hU
  refine ⟨V,hV,?_⟩
  intro χ hχ g hg hg' he
  obtain ⟨f,hf,hb,hc,ht⟩ := h χ hχ (P.isLift hg he)
  have hp : Semiconj π (correct χ f) g :=
    fun x => (P.act_proj (f x) (χ x)).trans (he x)
  let ψ : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (P.bijective ht hp)) hc
  exact ⟨ψ,P.translation_lift (ψ := ψ) ht hg' hp,hp,f,hf,hb,fun _ => rfl⟩

end TopFactor

end NilBohr.HKM
