module

public import PCoeff.TriadMeet

/-! # A transported interval of support with one returning point -/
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


theorem meet_link (hm : Moves g) (he : Acts g e) (hf : Acts g f)
    (ha : e z ≠ z) (hb : f z ≠ z)
    (h : ∀ a, e a ≠ a → f a ≠ a → a = z) :
    e z ∈ cluster (patches g 3) z :=
  step (meet hm he hf ha hb h) (by simp) (by simp)

theorem carry_link (hm : Moves g) (he : Acts g e) (hf : Acts g f)
    (ha : f x ≠ x) (hb : f (e x) ≠ e x)
    (h : ∀ a, f a ≠ a → f (e a) ≠ e a → a = x) :
    f x ∈ cluster (patches g 3) x := by
  apply meet_link hm hf ((he.trans hf hm).trans he.symm hm) ha
  · simpa only [Equiv.trans_apply,ne_eq,Equiv.symm_apply_eq] using hb
  intro a h₁ h₂
  apply h a h₁
  simpa only [Equiv.trans_apply,ne_eq,Equiv.symm_apply_eq] using h₂

end Triad

end PMix.Fixed
