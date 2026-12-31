module

public import PCoeff.SeaUniform
public import PCoeff.BarrierShrink

/-! # Transport of the uniform passage bound to an arbitrary cut -/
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


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

namespace Sea
variable {D E : Set ℝ} {A : ℝ}


omit [IsFiniteMeasure μ] in
theorem walk (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hd : 0 < d)
    (he : K * error W s t ≤ u)
    {M : List (Arrow (Fin k))} (h : Walk p M r₀) (hw : Widths M x a₀)
    (hz : 0 ≤ ∑ i, undo M z i) (hx : Independent a₀) :
    Uniform r₀ a₀ (undo M z) s u := by
  have hh (i : Fin k) : ∃ c > 0, ∃ Z' : Floor W r₀ a₀ (undo M z) c P,
      Calibrated Z' hm K := by
    have Z' : Floor W p x (product ℝ M *ᵥ undo M z) d P := by rw [cancel h]; exact Z
    have hc : Calibrated Z' hm K := by
      revert Z'
      rw [cancel h]
      intro Z'
      exact hA
    exact Barrier.shrink Z' hc h hw hd i
  intro i j U
  obtain ⟨c,hc,Z',hB⟩ := hh i
  exact uniform Z' hB hc hz hx he i j U

end Sea
end Riding
end Defect
end PMix.Fixed
