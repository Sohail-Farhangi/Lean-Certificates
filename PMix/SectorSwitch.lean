module

public import PMix.SectorLocal

/-! # Nested box commutators realize the local motion at any one offset -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {A : Set (Set X)} {x y z : X}
    {g : Γ → X → X} {e : Equiv.Perm X} {U : Set X} {d : ℕ}


open scoped Classical


variable {I T : Type*}

structure Switch (g : Γ → X → X) (U : I → Set X)
    (on : T → I → Prop) (loop : T → Equiv.Perm X) : Prop where
  apart : ∀ i j x, x ∈ U i → x ∈ U j → i = j
  acts : ∀ t, Acts g (loop t)
  rest : ∀ t a, (∀ i, a ∈ U i → ¬ on t i) → loop t a = a
  maps : ∀ t i, on t i → MapsTo (loop t) (U i) (U i)
  spin : ∀ t i, on t i → Cyclic (U i) (loop t)
  same : ∀ t s i, on t i → on s i → EqOn (loop t) (loop s) (U i)

namespace Switch
variable {U : I → Set X} {on : T → I → Prop} {loop : T → Equiv.Perm X}
  (h : Switch g U on loop) {s : T}

include h in
theorem off {i : I} {x : X} {t : T} (hx : x ∈ U i) (ht : ¬on t i) : loop t x = x := by
  exact h.rest t x (fun j hj ↦ (h.apart i j x hx hj) ▸ ht)

include h in
theorem isolate (hm : Moves g) (hs : ∀ i, on s i)
    (sep : ∀ i j, i ≠ j → ∃ t, (on t i ∧ ¬ on t j) ∨ (¬ on t i ∧ on t j))
    (i : I) : Localized g (U i) := by
  refine localized hm (h.maps s i (hs i)) ((loop s).injective.injOn)
    (h.spin s i (hs i)) ⟨_,h.acts s,fun _ _ ↦ rfl⟩ ?_
  intro a ha
  by_cases he : ∃ j, a ∈ U j
  · obtain ⟨j,hj⟩ := he
    obtain ⟨t,ht⟩ := sep i j (fun e ↦ ha (e.symm ▸ hj))
    rcases ht with ⟨hi,hj'⟩|⟨hi,hj'⟩
    · exact ⟨_,h.acts t,h.same t s i hi (hs i),h.off hj hj'⟩
    refine ⟨_,(h.acts s).trans (h.acts t).symm hm,?_,?_⟩
    · intro x hx
      exact (loop t).symm_apply_eq.mpr (h.off (h.maps s i (hs i) hx) hi).symm
    exact (loop t).symm_apply_eq.mpr (h.same s t j (hs j) hj' hj)
  exact ⟨_,h.acts s,fun _ _ ↦ rfl,h.rest s a (fun j hj _ ↦ he ⟨j,hj⟩)⟩

include h in
theorem same_component (hm : Moves g) (hs : ∀ i, on s i)
    (sep : ∀ i j, i ≠ j → ∃ t, (on t i ∧ ¬ on t j) ∨ (¬ on t i ∧ on t j))
    (size : ∀ i, (U i).Finite ∧ (U i).ncard = d)
    (t : T) (x : X) : loop t x ∈ cluster (patches g d) x := by
  by_cases hx : ∃ i, x ∈ U i ∧ on t i
  · obtain ⟨i,hi,ht⟩ := hx
    exact step (T := U i) ⟨h.isolate hm hs sep i,size i⟩ hi (h.maps t i ht hi)
  rw [h.rest t x (fun i hi ht ↦ hx ⟨i,hi,ht⟩)]
  exact root_mem _ _

end Switch
end PMix.Sectors
