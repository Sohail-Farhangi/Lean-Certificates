module

public import PCoeff.TriadPerm

/-! # Leaving finite subsets of a patch component -/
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


theorem act_in (hu : U ∈ patches g n) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ e : Equiv.Perm X, Acts g e ∧ e x = y ∧ MapsTo e U U ∧ ∀ a, a ∉ U → e a = a := by
  obtain ⟨f,he,hm,hi,hf,hp⟩ := hu.1 x hx y hy
  obtain ⟨e,h,hh⟩ := perm_of_finite hu.2.1 hm hi hf hp
  rw [show f = ⇑e from (funext hh).symm] at he hm hf
  exact ⟨e,h,he,hm,hf⟩

theorem exit (hi : (cluster (patches g n) x).Infinite)
    (hu : U.Finite) (hx : x ∈ U) :
    ∃ V ∈ patches g n, (U ∩ V).Nonempty ∧ ∃ a ∈ V, a ∉ U := by
  by_contra! hn
  apply hi
  apply hu.subset
  exact fun y hy ↦ hy _ (fun T ht hh a ha ↦ hn T ht hh a ha) hx

end Triad

end PMix.Fixed
