module

public import PCoeff.SeaWidth

/-! # A necessary condition uniform in the unknown vertical time -/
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


def Uniform (p : Rows (Fin k)) (x z : Fin k → ℝ) (s u : ℝ) :=
  ∀ i j U, breadth x i j U |s| * split p z i j U ≤ u

omit [IsFiniteMeasure μ] in
theorem uniform (Z : Floor W p x z d P) (hA : Calibrated Z hm A)
    (hd : 0 < d) (hz : 0 ≤ ∑ l, z l) (hx : Independent x)
    (he : A * error W s t ≤ u) : Uniform p x z s u := by
  intro i j U
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
    exact (forward Z hA hd hz hx h i j U t).trans he
  rw [abs_of_nonpos h]
  refine (forward Z hA hd hz hx (neg_nonneg.mpr h) i j U (-t)).trans ?_
  rwa [symmetric]

end Sea
end Riding
end Defect
end PMix.Fixed
