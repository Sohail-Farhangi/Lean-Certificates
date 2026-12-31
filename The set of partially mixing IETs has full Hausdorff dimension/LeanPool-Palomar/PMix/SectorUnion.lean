module

public import PMix.SectorSym

/-! # Enlarging a patch without losing its pair symmetries -/
@[expose] public section
namespace PMix.Sectors
open Set

variable {X Y : Type*} {B : X → X → Y} {U V : Set X} {z : X} {c : Y}

def Within (B : X → X → Y) (U : Set X) (x y : X) : Prop :=
  ∃ g : X → X, g x = y ∧ Set.MapsTo g U U ∧ Set.InjOn g U ∧
    (∀ u, u ∉ U → g u = u) ∧ ∀ a b, B (g a) (g b) = B a b

variable {x y w : X}
theorem Within.comp (h : Within B U x y) (k : Within B U y w) : Within B U x w := by
  obtain ⟨f,hf,hm,hi,ho,he⟩ := h
  obtain ⟨g,hg,gn,gi,go,ge⟩ := k
  refine ⟨g ∘ f,by rw [Function.comp_apply,hf,hg],gn.comp hm,gi.comp hi hm,?_,?_⟩
  · intro a ha
    rw [Function.comp_apply,ho _ ha,go _ ha]
  exact fun a b ↦ (ge _ _).trans (he _ _)

theorem Within.mono (h : Within B U x y) (hs : U ⊆ V) : Within B V x y := by
  obtain ⟨f,hf,hm,hi,ho,he⟩ := h
  refine ⟨f,hf,?_,?_,fun a ha ↦ ho a (fun hn ↦ ha (hs hn)),he⟩
  · intro a ha
    by_cases h : a ∈ U
    · exact hs (hm h)
    rwa [ho a h]

  intro a _ b _ h
  by_cases ha : a ∈ U
  · by_cases hb : b ∈ U
    · exact hi ha hb h
    rw [ho b hb] at h
    exact False.elim (hb (h ▸ hm ha))
  rw [ho a ha] at h
  by_cases hb : b ∈ U
  · exact False.elim (ha (h.symm ▸ hm hb))
  rwa [ho b hb] at h

theorem TransitiveOn.join (h : TransitiveOn B U) (k : TransitiveOn B V)
    (hu : z ∈ U) (hv : z ∈ V) : TransitiveOn B (U ∪ V) := by
  have toZ (a : X) (ha : a ∈ U ∪ V) : Within B (U ∪ V) a z := by
    rcases ha with ha|ha
    · exact Within.mono (h a ha z hu) subset_union_left
    exact Within.mono (k a ha z hv) subset_union_right
  have ofZ (a : X) (ha : a ∈ U ∪ V) : Within B (U ∪ V) z a := by
    rcases ha with ha|ha
    · exact Within.mono (h z hu a ha) subset_union_left
    exact Within.mono (k z hv a ha) subset_union_right
  exact fun a ha b hb ↦ (toZ a ha).comp (ofZ b hb)

end PMix.Sectors
