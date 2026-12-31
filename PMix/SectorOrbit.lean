module

public import PMix.SectorRegion
public import Mathlib.Data.Set.Finite.Basic

/-! # Local sector symmetries force an infinite stabilizer orbit -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {U V O : Set X} {patches : Set (Set X)} {g : Γ → X → X} {z w : X}

def PairLink (g : Γ → X → X) (x y a b : X) := ∃ i, g i x = a ∧ g i y = b

def Localized (g : Γ → X → X) (U : Set X) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ f : X → X, f x = y ∧ Set.MapsTo f U U ∧
    Set.InjOn f U ∧ (∀ u, u ∉ U → f u = u) ∧
      ∀ a b, PairLink g a b (f a) (f b) ∧ PairLink g (f a) (f b) a b

structure Moves (g : Γ → X → X) : Prop where
  id : ∃ i, ∀ x, g i x = x
  comp : ∀ i j, ∃ k, ∀ x, g k x = g j (g i x)

theorem PairLink.trans (hm : Moves g) {i j a b x y : X}
    (h : PairLink g x y i j) (k : PairLink g i j a b) : PairLink g x y a b := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := k
  obtain ⟨u,hu⟩ := hm.comp s t
  exact ⟨u,hu x,hu y⟩

theorem Localized.link (h : Localized g U) (hm : Moves g) (i j : X) :
    TransitiveOn (PairLink g i j) U := by
  intro x hx y hy
  obtain ⟨f,hf,h₁,h₂,h₃,he⟩ := h x hx y hy
  refine ⟨f,hf,h₁,h₂,h₃,fun a b ↦ propext ?_⟩
  exact ⟨fun hh ↦ hh.trans hm (he a b).2,fun hh ↦ hh.trans hm (he a b).1⟩

theorem Region.reaches (h : Region patches O) (hs : Seed patches U V z w)
    (hm : Moves g) (hl : ∀ T ∈ patches, Localized g T)
    {x y b : X} (hy : y ∈ O) (hb : b ∈ O) (hne : x ≠ y) (hne' : x ≠ b) :
    PairLink g x y x b := by
  have hh := fun T ht ↦ (hl T ht).link hm x y
  obtain ⟨i,hi⟩ := hm.id
  have hid : PairLink g x y x y := ⟨i,hi x,hi y⟩
  by_cases hx : x ∈ O
  · have hf := h.flat hh hs
    rwa [hf x hx b hb hne',← hf x hx y hy hne]
  rwa [h.outside hh hx hy b hb]

end PMix.Sectors
