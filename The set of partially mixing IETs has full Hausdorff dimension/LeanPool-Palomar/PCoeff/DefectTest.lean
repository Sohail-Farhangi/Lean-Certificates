module

public import PCoeff.DefectMeasured
public import PCoeff.EdgeToll

/-! # Agreement gives the finite-word score with no loss in its coefficient -/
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
variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}

theorem Room.test (h : Room m x z d g) (hc : Calibrated Z hm (height p z ⬝ᵥ x))
    (hf : Room.Full p x z P) (hn : Separated p (height p z)) (hμ : μ.real Set.univ = 1)
    (hs : |s| ≤ d) (ht : 0 < t) (he : error W s t < 1) :
    ∃ w : List (Fin k), cost (height p z) w = t ∧
      Return.Above p x z (vector w) (1 - error W s t) := by
  obtain ⟨w,hw,hj⟩ := h.record_exists Z hf hμ hs ht he
  refine ⟨w,hw,fun i ↦ by rw [hj]; exact hs.trans (h.wide i),?_⟩
  rw [hj,mul_comm,← seek_mass W hμ,hc _ (seek_meas W s t),value,Edge.weight,tally,tally,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ h.measured Z hs ht hw hn i

end Defect

end PMix.Fixed
