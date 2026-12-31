module

public import PCoeff.PathFollow

/-! # A common set for both the source and target of a first excursion -/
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


namespace Windward
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}


def stain (W : Axes μ) (s t a : ℝ) (N : ℕ) :=
  PathCost.faults W s t N ∪ W.V.move a ⁻¹' PathCost.faults W s t N

omit [IsFiniteMeasure μ] in
theorem measurable_stain (W : Axes μ) (s t a : ℝ) (N : ℕ) :
    MeasurableSet (stain W s t a N) :=
  (measurable_faults ..).union ((measurable_faults ..).preimage (W.ver _).measurable)

omit [IsFiniteMeasure μ] in
theorem stain_le (W : Axes μ) (s t a : ℝ) (N : ℕ) :
    μ.real (stain W s t a N) ≤ 4*N*error W s t := by
  refine (measureReal_union_le ..).trans ?_
  rw [(W.ver _).measureReal_preimage (measurable_faults ..).nullMeasurableSet]
  linarith only [PathCost.faults_le W s t N]

end Windward
end Riding
end Defect
end PMix.Fixed
