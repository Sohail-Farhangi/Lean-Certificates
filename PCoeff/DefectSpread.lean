module

public import PCoeff.DefectChargeColumn

/-! # One reliable anchor controls the entire normalized chart -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (h : Calibrated Z hm T)


omit [IsFiniteMeasure μ] in
theorem Calibrated.spread (hc : Calibrated Z hm T) (h₀ : ∑ l, x l = 1)
    (h₁ : ∑ l, height p z l = 1)
    (hb : FlatBase W x P d) (ha : a ∈ base x) (ha' : a+s ∈ base x)
    (hb₀ : b ∈ Ico 0 d) (hb₁ : b+v ∈ Ico 0 d)
    (h : W.V.move t (P a b) = P (a+s) (b+v)) :
    T * error W s (t-v) ≤ 2*|s| + stripLaw.real (faults W t (P a b)) := by
  rw [error,hc _ (measurable W _ _)]
  refine (Finset.sum_le_sum fun i _ ↦ Z.charge_column hm h₀ hb ha ha' hb₀ hb₁ h i).trans_eq ?_
  rw [← Finset.mul_sum,h₁,mul_one]

def Anchor (x : Fin k → ℝ) (P : ℝ → ℝ → X) (d ε : ℝ)
    (G : Set X) :=
  ∀ p ∈ G, ∀ q ∈ G, ∃ a b s v : ℝ, a ∈ base x ∧ a+s ∈ base x ∧
    b ∈ Ico 0 d ∧ b+v ∈ Ico 0 d ∧ p = P a b ∧ q = P (a+s) (b+v) ∧ |s| ≤ ε ∧ |v| ≤ ε

end Defect

end PMix.Fixed
