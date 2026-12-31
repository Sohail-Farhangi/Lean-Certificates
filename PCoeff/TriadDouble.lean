module

public import PCoeff.TriadCarry

/-! # Both sides of a singleton transport return lie in their own components -/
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


theorem double_link (hm : Moves g) (he : Acts g e) (hf : Acts g f)
    (ht : e x = y) (ha : f x ≠ x) (hb : f y ≠ y)
    (h : ∀ a, f a ≠ a → f (e a) ≠ e a → a = x) :
    f x ∈ cluster (patches g 3) x ∧ f y ∈ cluster (patches g 3) y := by
  subst y
  refine ⟨carry_link hm he hf ha hb h,carry_link hm he.symm hf hb ?_ ?_⟩
  · rwa [Equiv.symm_apply_apply]
  intro a h₁ h₂
  exact e.symm_apply_eq.mp (h _ h₂ (by rwa [Equiv.apply_symm_apply]))

end Triad

end PMix.Fixed
