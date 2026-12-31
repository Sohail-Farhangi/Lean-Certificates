module

public import PCoeff.BarrierBrief

/-! # The finite top-strip test -/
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

namespace Barrier
open Prism.Shape
variable {l h : Fin k}

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


def quick (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (V : List (Fin k)) (y : ℝ) :=
  let t := y - Edge.cost (height p z) V - L p z j
  Here p z j t ∧ brief p z j t i (profile p i j V)

theorem route_brief (hf : ∀ l, profile p i j V l ≤ 1) :
    route p z i j V y ↔ quick p z i j V y :=
  and_congr_right fun _ ↦ reduce (fun _ e ↦ short_vector e hf)

theorem top_brief (hp : p.Valid) :
    y ∈ upperSet p z i j C ↔
      y ∈ Ico 0 (L p z i) ∧ (quick p z i j [] y ∨ (j ∈ C ∧ quick p z i i [j] y)) :=
  and_congr_right fun _ ↦ or_congr (route_brief (bound_none hp i j))
    (and_congr_right fun _ ↦ route_brief (bound_one hp i j))

end Barrier

end Riding

end Defect

end PMix.Fixed
