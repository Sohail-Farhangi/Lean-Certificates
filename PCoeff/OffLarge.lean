module

public import PCoeff.Cloud

/-! # Ball bounds remove the support volume factor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


theorem off_cut (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hR : 0 ≤ R)
    (hp : P.Bound y r A) {a D B : ℝ} (h₁ : r ≤ D) (h₂ : |a| ≤ D) (hb : 0 ≤ B)
    (h : ∀ x : Space d, |paired r s R a x| ≤ B) (x : Space d) :
    |P.avg (fun i ↦ paired r s R a (y i-x))| ≤ B * (A * ((2+R)*D)^d) := by
  have h₃ : r ≤ (2+R)*D := by nlinarith only [h₁,hr,mul_nonneg hR (hr.le.trans h₁)]
  refine le_trans (P.sum_event (V := {i | ‖y i - x‖ ≤ (2+R)*D}) (fun i ↦ h _) ?_)
    (mul_le_mul_of_nonneg_left (hp x _ h₃) hb)
  intro i hi
  apply paired_empty hr hs hsr
  have hx : (2+R)*D < ‖y i-x‖ := lt_of_not_ge hi
  linarith only [h₁,hx,mul_le_mul_of_nonneg_right h₂ hR]

theorem off_large (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r) (hR : 0 ≤ R)
    (hp : P.Bound y r A) {a : ℝ} (h : r ≤ |a|) (x : Space d) :
    |P.avg (fun i ↦ paired r s R a (y i-x))| ≤
      (r/|a|) * (4 * (2+R)^d) * A := by
  have ha := hr.trans_le h
  refine (off_cut hr hs hsr hR hp h le_rfl (by positivity)
    (paired_cancel hr hs hsr R (abs_pos.mp ha)) x).trans_eq ?_
  rw [mul_pow]
  field_simp
  ring

end Radial

end PMix.Fixed
