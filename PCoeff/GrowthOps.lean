module

public import PCoeff.GrowthBase

/-! # Addition, fixed powers and one common budget -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pressure
open Real
variable {ι : Type} {r f g : ι → ℝ}


theorem Grows.add (h : Grows r f) (g' : Grows r g) : Grows r (fun i ↦ f i + g i) := by
  obtain ⟨B,b,hB,hb,h⟩ := h
  obtain ⟨D,d,hD,hd,g'⟩ := g'
  refine ⟨B+D,b+d,add_nonneg hB hD,add_nonneg hb hd,fun i hi ↦ ?_⟩
  obtain ⟨hf,hf'⟩ := h i hi
  obtain ⟨hg,hg'⟩ := g' i hi
  refine ⟨add_nonneg hf hg,(add_le_add hf' hg').trans ?_⟩
  rw [add_mul B]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) hi)) hB)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb) hi)) hD)

theorem Grows.pow (h : Grows r f) (n : ℕ) : Grows r (fun i ↦ f i ^ n) := by
  induction n with
  | zero => simpa using Grows.const r zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem Grows.budget_exists (h : Grows r f) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 0 ≤ r i → f i ≤ budget D (r i) := by
  obtain ⟨B,b,hB,hb,h⟩ := h
  refine ⟨1+B+b,by linarith,fun i hi ↦ (h i hi).2.trans ?_⟩
  exact mul_le_mul (by linarith) (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith) hi)) (exp_pos _).le (by linarith)

end Pressure

end PMix.Fixed
