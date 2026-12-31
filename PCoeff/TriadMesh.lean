module

public import PCoeff.TriadPerm

/-! # A box switch with no hypothesis on the cycles of a corner permutation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}

variable {I T : Type*} {U₀ : I → Set X} {on : T → I → Prop} {run : T → Equiv.Perm X}


structure Mesh (g : Γ → X → X) (U : I → Set X)
    (on : T → I → Prop) (run : T → Equiv.Perm X) : Prop where
  finite : ∀ i, (U i).Finite
  apart : ∀ i j x, x ∈ U i → x ∈ U j → i = j
  acts : ∀ t, Acts g (run t)
  rest : ∀ t a, (∀ i, a ∈ U i → ¬ on t i) → run t a = a
  maps : ∀ t i, on t i → MapsTo (run t) (U i) (U i)
  same : ∀ t s i, on t i → on s i → EqOn (run t) (run s) (U i)
namespace Mesh
variable {U : I → Set X} {on : T → I → Prop} {loop : T → Equiv.Perm X}
  (h : Mesh g U on loop) {s : T}

include h in
theorem off {i : I} {x : X} {t : T} (hx : x ∈ U i) (ht : ¬on t i) : loop t x = x := by
  exact h.rest t x (fun j hj ↦ (h.apart i j x hx hj) ▸ ht)

include h in
theorem isolate (hm : Moves g) (hs : ∀ i, on s i)
    (sep : ∀ i j, i ≠ j → ∃ t, (on t i ∧ ¬ on t j) ∨ (¬ on t i ∧ on t j))
    (i : I) : ∃ e : Equiv.Perm X, Acts g e ∧ EqOn e (loop s) (U i) ∧
      ∀ a, a ∉ U i → e a = a := by
  suffices h₀ : Spin g (U i) (partialOn (U i) (loop s)) by
    obtain ⟨e,he,hh⟩ := perm_of_finite (h.finite i) h₀.into h₀.inj h₀.fix h₀.link
    exact ⟨e,he,fun a ha ↦ (hh a).trans (ite_eq_left ha),fun a ha ↦ (hh a).trans (h₀.fix a ha)⟩
  refine restrict_spin hm (h.maps s i (hs i)) ((loop s).injective.injOn)
    ⟨_,h.acts s,fun _ _ ↦ rfl⟩ ?_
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

end Mesh

end Triad

end PMix.Fixed
