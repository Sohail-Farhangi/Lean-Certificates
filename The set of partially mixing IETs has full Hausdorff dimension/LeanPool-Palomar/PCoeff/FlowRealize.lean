module

public import PCoeff.FlowGain

/-! # A high endpoint score guarantees small flow error -/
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

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


theorem realize (h : Room m x z d g)
    (hc : Calibrated Z hm (height p z ⬝ᵥ x))
    (ha : 0 < height p z ⬝ᵥ x) (hμ : μ.real Set.univ = 1)
    (hs : |s| ≤ d) (hv : (1-u) * (height p z ⬝ᵥ x) ≤ Edge.value p x z f s) :
    error W s (height p z ⬝ᵥ f) ≤ u := by
  have he : Edge.value p x z f s ≤ (1-error W s (height p z ⬝ᵥ f)) * (height p z ⬝ᵥ x) := by
    rw [mul_comm,← seek_mass W hμ,hc _ (seek_meas W s _),value,Edge.weight,tally,tally,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ gain Z hm hs h.wide f i
  have hn := le_of_mul_le_mul_right (hv.trans he) ha
  exact (sub_le_sub_iff_left _).mp hn

end Defect
end PMix.Fixed
