module

public import PCoeff.Approach

/-! # The class pressure identity from covering and insertion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure
namespace Section
variable (S : Section k) (R : Orders k)


theorem class_formula (hk : 1 ≤ k) (hu : S.Cover R) (hl : S.Insert R g) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      inClass R g (both u) = inClass R false (pm u) ∧
      (inClass R false (pm u)).toReal = rhs (k:=k) (S.p u) := by
  filter_upwards [S.upper R hk hu,S.lower R hl] with u h₁ h₂
  have hf : inClass R false (pm u) ≠ ∞ :=
    ne_of_lt (class_le.trans_lt (lt_top_iff_ne_top.mpr (P_ne_top hk)))
  have h : inClass R g (both u) ≤ inClass R false (pm u) := by
    have h' : inClass R g (both u) ≤ inClass R g (pm u) := class_mono fun _ ht ↦ ht.1
    cases g
    · exact h'
    exact h'.trans (class_flag R _ false)
  have hd := ENNReal.toReal_mono hf h
  exact ⟨(ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top hf h) hf).mp
    (le_antisymm hd (h₁.trans h₂)), le_antisymm h₁ (h₂.trans hd)⟩

end Section
end PMix.Fixed
