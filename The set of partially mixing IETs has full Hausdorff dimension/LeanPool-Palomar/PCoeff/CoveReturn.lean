module

public import PCoeff.CoveHeights
public import PCoeff.CoveCircuit

/-! # Endpoint coincidence along the unfolded return path -/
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

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀


theorem returns (hc : z ∈ cone p) (ha : 0 ≤ a) (hb : a < height p z i-height p z j) :
    reaches p z i i (i::(V++U)) (a-L p z i) := by
  have hh := height_nn hc j
  rw [reaches,Here,Here,← height_roof,L₀.circuit_height,
    show L p z i + (a-L p z i) = a by ring,
    show L p z i + (a-L p z i - -height p z j) = a+height p z j by ring]
  exact ⟨⟨ha,by linarith⟩,add_nonneg ha hh,by linarith⟩

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
