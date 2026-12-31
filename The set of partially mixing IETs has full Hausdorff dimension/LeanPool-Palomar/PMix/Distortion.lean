module

public import PMix.Pyramid
public import PMix.Contraction

/-! # Distortion independent of the length and choice of a word (§4.4) -/
@[expose] public section
noncomputable section
open Set MeasureTheory Matrix Finset
open scoped Matrix ENNReal
namespace PMix.SectionMap

variable {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {x : Fin k → ℝ}
  {δ : ℝ} {s U : Set (Fin k → ℝ)}

def entries (A : Matrix (Fin k) (Fin k) ℝ) : ℝ := ∑ j, ∑ i, A i j

theorem mass_ge_entries (hc : ∀ j, 0 < ∑ i, A i j) (hx : ∀ i, δ ≤ x i) :
    δ * entries A ≤ mass A x := by
  rw [mass_as_column_sum,entries,mul_sum]
  exact sum_le_sum fun j _ ↦ by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx _) (hc j).le

theorem mass_le_entries (hc : ∀ j, 0 < ∑ i, A i j) (hx : x ∈ simplex k) :
    mass A x ≤ entries A := by
  rw [mass_as_column_sum,entries]
  exact sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hc j).le (simplex_le hx j)

theorem distortion (ha : ∀ i j, 0 ≤ A i j) (hc : ∀ j, 0 < ∑ i, A i j)
    (hd : |A.det| = 1) (hδ : 0 < δ) (hu : U ⊆ simplex k)
    (hf : ∀ x ∈ U, ∀ i, δ ≤ x i) (hne : U.Nonempty) (hs : s ⊆ U)
    (hU : MeasurableSet U) (hs' : MeasurableSet s)
    (hAU : MeasurableSet (project A '' U)) (hAs : MeasurableSet (project A '' s)) :
    (coneVolume k).real (project A '' U) * (coneVolume k).real s ≤
      δ⁻¹ ^ k * (coneVolume k).real U * (coneVolume k).real (project A '' s) := by
  obtain ⟨x,hx⟩ := hne
  have hp : 0 < entries A := (mass_pos hc (hu hx)).trans_le (mass_le_entries hc (hu hx))
  have h₁ := upper_real hu hU hAU hd (mul_pos hδ hp) (fun _ h ↦ mass_ge_entries hc (hf _ h))
  have h₂ := lower_real (hs.trans hu) hs' hAs ha hc hd hp (fun _ h ↦ mass_le_entries hc (hu (hs h)))
  rw [mul_inv, mul_pow] at h₁
  refine (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (coneVolume k).real s from ENNReal.toReal_nonneg)).trans ?_
  rw [mul_right_comm (δ⁻¹ ^ k), mul_assoc]
  exact mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by positivity) ENNReal.toReal_nonneg)

end PMix.SectionMap
