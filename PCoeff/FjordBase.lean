module

public import PCoeff.FerryArrival
public import PCoeff.FerryFinish

/-! # The whole base of one later column at a single earlier level -/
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


namespace Fjord
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}


theorem unroll (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (j : Fin k) :
    ∃ o a, ∀ v ∈ Ico (0:ℝ) (a₀ j), v+a ∈ Ico 0 (x o) ∧
      P (L r₀ a₀ j+v) 0 = P (L p x o+(v+a)) 0 := by
  have hz : (0:ℝ) ∈ Ico 0 (height r₀ (undo J z) j) := ⟨le_rfl,Z₁.high _⟩
  rw [← Traverse.cost_label h Z.valid z j] at hz
  obtain ⟨B,i,C,he,hb⟩ := Glen.phase _ hz
  have hB : B = [] := Edge.cost_zero Z.high
    (by linarith only [hb.1,Edge.cost_nn Z.high B])
  subst B
  refine ⟨i,a₀ ⬝ᵥ Ferry.anchor p r₀ J i j [],?_⟩
  intro v hv
  obtain ⟨hf,hh⟩ := Ferry.locate h Z.valid hw he hv
  exact ⟨hh,by rw [← Riding.climb Z hf]; simp [Edge.cost,dotProduct,vector,PMix.Rauzy.visits]⟩

end Fjord
end Riding
end Defect
end PMix.Fixed
