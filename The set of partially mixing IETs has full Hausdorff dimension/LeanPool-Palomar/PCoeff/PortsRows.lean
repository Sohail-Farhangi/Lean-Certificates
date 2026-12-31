module

public import PCoeff.BarrierQuick
public import PCoeff.PrismRank

/-! # Vector forms of the two row positions -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}


abbrev left (p : Rows (Fin k)) (i : Fin k) := vector (prior i p.top)
abbrev right (p : Rows (Fin k)) (i : Fin k) := vector (prior i p.bottom)
abbrev point (i : Fin k) : Fin k → ℝ := Pi.single i 1

theorem read_eq (he : ∀ x : Fin k → ℝ, x ⬝ᵥ a₀ = x ⬝ᵥ b₀) : a₀ = b₀ := by
  funext j
  simpa only [point,single_dotProduct,one_mul] using he (point j)

theorem step_row (ha : After B i j) :
    vector (prior j B) = vector (prior i B) + point i := by
  apply read_eq
  intro x
  rw [dotProduct_add,prior_span,prior_span,point,dotProduct_single_one,ha x]

theorem switch (hp : p.Valid) (i : Fin k) : right p i - left p i = height p (point i) := by
  apply read_eq
  intro x
  rw [right,left,dotProduct_sub,prior_span,prior_span,dotProduct_comm x,← Arc.dual hp,
    point,dotProduct_single_one]
  rfl

end Ports

end Riding

end Defect

end PMix.Fixed
