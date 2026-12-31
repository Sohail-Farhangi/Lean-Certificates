module

public import Mathlib.Data.Set.Function


/-! # Local symmetry when two families of sector permutations intersect once

All that is needed is simultaneous invariance. For two distinct points of
the first support, move the second to the shared point. Hold the first
fixed and move the shared point out of the first support. The remaining
choice of first point can then be erased. -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Y : Type*} {U V : Set X} {z : X} {B : X → X → Y}

def TransitiveOn (B : X → X → Y) (U : Set X) : Prop :=
    ∀ x ∈ U, ∀ y ∈ U, ∃ g : X → X, g x = y ∧ Set.MapsTo g U U ∧
      Set.InjOn g U ∧ (∀ u, u ∉ U → g u = u) ∧ ∀ a b, B (g a) (g b) = B a b

theorem diagonal (h : TransitiveOn B U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    B x x = B y y := by
  obtain ⟨g,hg,_,_,_,he⟩ := h x hx y hy
  rw [← hg,he]

theorem off_diagonal (hu : TransitiveOn B U) (hv : TransitiveOn B V)
    (hz : z ∈ U) (hz' : z ∈ V) (meet : ∀ x ∈ U, x ∈ V → x = z)
    {w : X} (hw : w ∈ V) (hw' : w ∉ U)
    {i j : X} (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) :
    B i j = B z w := by
  obtain ⟨g,hg,hmap,h1,_,he⟩ := hu j hj z hz
  have gi := hmap hi
  have gout : g i ∉ V := fun hit ↦ hij (h1 hi hj ((meet _ gi hit).trans hg.symm))
  obtain ⟨f,hf,_,_,fix,hf'⟩ := hv z hz' w hw
  obtain ⟨k,hk,_,_,fk,hk'⟩ := hu (g i) gi z hz
  calc
    _ = B (g i) (g j) := (he i j).symm
    _ = B (g i) z := by rw [hg]
    _ = B (f (g i)) (f z) := (hf' _ _).symm
    _ = B (g i) w := by rw [fix _ gout,hf]
    _ = B (k (g i)) (k w) := (hk' _ _).symm
    _ = _ := by rw [hk,fk _ hw']

end PMix.Sectors
