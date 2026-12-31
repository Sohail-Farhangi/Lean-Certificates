module

public import PCoeff.TriadExit

/-! # Without a crossing at most one new point is added by a triple -/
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


def Tight (g : Γ → X → X) (x : X) :=
  ∀ z ∈ cluster (patches g 3) x, ¬ Crossing g 3 z

theorem one_new (hn : Tight g x) (hu : U ∈ patches g 3) (hv : V ∈ patches g 3)
    (hz : z ∈ cluster (patches g 3) x) (h₁ : z ∈ U) (h₂ : z ∈ V)
    (ha : a ∈ V) (ha' : a ∉ U) (hb : b ∈ V) (hb' : b ∉ U) : a = b := by
  by_contra hab
  have h₃ : z ≠ a := fun h ↦ ha' (h ▸ h₁)
  have h₄ : z ≠ b := fun h ↦ hb' (h ▸ h₁)
  have he : ({z,a,b} : Set X) = V :=
    eq_of_subset_of_ncard_le (by simp [insert_subset_iff,h₂,ha,hb])
      (le_of_eq (hv.2.2.trans (ncard_eq_three.mpr ⟨z,a,b,h₃,h₄,hab,rfl⟩).symm)) hv.2.1
  apply hn z hz
  refine ⟨U,V,a,hu,hv,h₁,h₂,?_,ha,ha'⟩
  intro t ht ht'
  rw [← he,mem_insert_iff,mem_insert_iff,mem_singleton_iff] at ht'
  rcases ht' with rfl|rfl|rfl
  · rfl
  · exact False.elim (ha' ht)
  exact False.elim (hb' ht)

theorem another (hn : Tight g x) (hu : U ∈ patches g 3) (hv : V ∈ patches g 3)
    (hz : z ∈ cluster (patches g 3) x) (h₁ : z ∈ U) (h₂ : z ∈ V)
    (ha : a ∈ V) (ha' : a ∉ U) :
    ∃ b ∈ U, b ∈ V ∧ b ≠ z := by
  by_contra! hh
  exact hn z hz ⟨U,V,a,hu,hv,h₁,h₂,hh,ha,ha'⟩

end Triad

end PMix.Fixed
