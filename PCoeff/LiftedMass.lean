module

public import PCoeff.Lift
public import PCoeff.Total

/-! # Recovering a finite pair probability -/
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

variable {F : ι → Space d → ℝ} {D : ι → ι → ℝ} {a V : ℝ}


namespace Lifts
variable (L : Lifts F D R V) (P : Law ι)
include L

theorem pair_inner (x : Space d) : (∫ y, pairs P F D x y) =
    P.avg (fun i ↦ P.avg fun j ↦ D i j * F i x * ∫ y, F j y) := by
  have hi := fun i j ↦ (L.integrable j).const_mul (D i j*F i x)
  unfold pairs
  rw [P.avg_integral (fun i ↦ P.avg_int (hi i))]
  apply congrArg P.avg
  funext i
  rw [P.avg_integral (hi i)]
  simp only [integral_const_mul]

theorem pair_total : (∫ x, ∫ y, pairs P F D x y) =
    P.avg (fun i ↦ P.avg fun j ↦ D i j * (∫ x, F i x) * ∫ y, F j y) := by
  have hi := fun i j ↦ ((L.integrable i).const_mul (D i j)).mul_const (∫ y, F j y)
  simp only [L.pair_inner]
  rw [P.avg_integral (fun i ↦ P.avg_int (hi i))]
  apply congrArg P.avg
  funext i
  rw [P.avg_integral (hi i)]
  simp only [integral_mul_const,integral_const_mul]

theorem pair_bound (ha : 0 ≤ a) (hf : ∀ i, a ≤ ∫ x, F i x) (hV : 0 ≤ V) :
    (P.avg fun i ↦ P.avg (D i))*a*a ≤
    2 * V * ∫ x, cone R x*(marginal P F x)^2 := by
  refine le_trans ?_ ((L.lifted P).total hV)
  rw [L.pair_total,← P.right,← P.right]
  apply P.mono
  intro i
  rw [← P.right,← P.right]
  exact P.mono fun j ↦ mul_le_mul (mul_le_mul_of_nonneg_left (hf i) (L.unit i j).1)
    (hf j) ha (mul_nonneg (L.unit i j).1 (ha.trans (hf i)))

end Lifts

end Radial

end PMix.Fixed
