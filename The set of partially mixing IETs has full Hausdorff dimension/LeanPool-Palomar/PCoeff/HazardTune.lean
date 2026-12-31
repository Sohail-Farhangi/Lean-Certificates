module

public import PCoeff.HazardPrice
public import PCoeff.TrailStretch

/-! # The reference heights adapted to a horizontal window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Hinge.Strand

def tuned (j w : Fin k) (a u : ℝ) (m : Fin k) := 2 / ratios j w a u m

theorem tune (j w : Fin k) (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) :
    Tall (tuned j w a u) ∧ ∀ m, tuned j w a u m ≤ 2/u := by
  have hp : 0 < a := hu.trans_le ha
  have h (m : Fin k) : ratios j w a u m ∈ Icc u 2 := by
    unfold ratios
    split_ifs <;> constructor <;> linarith
  exact ⟨fun m ↦ (one_le_div (hu.trans_le (h m).1)).mpr (h m).2,
    fun m ↦ div_le_div_of_nonneg_left (by norm_num) hu (h m).1⟩

theorem cancel_tune (j w : Fin k) (ha : 0 < a) (hu : 0 < u) (x : Fin k → ℝ) :
    stretch j w a u (Matrix.toLin' (diagonal (tuned j w a u)) x) = (2:ℝ) • x := by
  funext m
  have ht : 0 < ratios j w a u m := by unfold ratios; split_ifs <;> positivity
  rw [stretch_at,Matrix.toLin'_apply,Matrix.mulVec_diagonal,← mul_assoc,tuned,
    mul_div_cancel₀ _ ht.ne',Pi.smul_apply,smul_eq_mul]

end Hazard
end Prism
end PMix.Fixed
