module

public import PMix.ZipIncrements

/-! # Zipper increments of an even reversal -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal PMix.Wedge Set
open scoped Matrix

variable {n : ℕ} {r : Fin (n+1) → ℝ} {a : ℕ → ℝ}

theorem roof_injective (he : Even (n+1)) :
    Function.Injective (roof (reversal n)) := by
  intro b c h
  have hx (x : Fin (n+1) → ℝ) : roof (reversal n) x = -(form ℝ (n+1) *ᵥ x) := by
    rw [← jump_form]
    funext i
    simp [roof,L,R,Rows.jump]
  rw [hx,hx,neg_inj] at h
  exact Matrix.mulVec_injective_of_isUnit (form_isUnit ℝ he) h

end PMix.Zip
