module

public import PMix.SectorSpin

/-! # Two-point localization requires separation of only one other point -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {A : Set (Set X)} {x y z : X}
    {g : Γ → X → X} {e : Equiv.Perm X} {U : Set X} {d : ℕ}


open scoped Classical

noncomputable def partialOn (U : Set X) (f : X → X) (x : X) := if x ∈ U then f x else x

theorem restrict_spin (hm : Moves g) {f : X → X}
    (hf : MapsTo f U U) (hi : InjOn f U)
    (hex : ∃ e : Equiv.Perm X, Acts g e ∧ EqOn e f U)
    (hs : ∀ a ∉ U, ∃ e : Equiv.Perm X, Acts g e ∧ EqOn e f U ∧ e a = a) :
    Spin g U (partialOn U f) := by
  have he : EqOn (partialOn U f) f U := fun x hx ↦ ite_eq_left hx
  refine ⟨fun x hx ↦ (he hx).symm ▸ hf hx,?_,fun a ha ↦ ite_eq_right ha,?_⟩
  · intro a ha b hb h
    rw [he ha,he hb] at h
    exact hi ha hb h
  intro a b
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · obtain ⟨e,he',hu⟩ := hex
    exact ⟨e,he',(hu ha).trans (he ha).symm,(hu hb).trans (he hb).symm⟩
  · obtain ⟨e,he',hu,hb'⟩ := hs b hb
    exact ⟨e,he',(hu ha).trans (he ha).symm,by simp [partialOn,hb,hb']⟩
  · obtain ⟨e,he',hu,ha'⟩ := hs a ha
    exact ⟨e,he',by simp [partialOn,ha,ha'],(hu hb).trans (he hb).symm⟩
  obtain ⟨e,he',ha',hb'⟩ := (Spin.unit hm U).approx a b
  exact ⟨e,he',by simp [partialOn,ha,ha'],by simp [partialOn,hb,hb']⟩

theorem localized (hm : Moves g) {f : X → X}
    (hf : MapsTo f U U) (hi : InjOn f U) (hc : Cyclic U f)
    (hex : ∃ e : Equiv.Perm X, Acts g e ∧ EqOn e f U)
    (hs : ∀ a ∉ U, ∃ e : Equiv.Perm X, Acts g e ∧ EqOn e f U ∧ e a = a) :
    Localized g U := by
  apply (restrict_spin hm hf hi hex hs).localize hm
  intro S hS hn ht
  refine hc _ hS hn ?_
  intro a ha
  simpa [partialOn,hS ha] using ht ha

end PMix.Sectors
