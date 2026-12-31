module

public import PCoeff.ChimeTransfer

/-! # Signed links under concatenation and reversal -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


theorem Run.reverse (h : Run W P p x i β u v r c) :
    Run W P p x i β v u (-r) (-c) := by
  constructor
  · rw [← h.1,← W.V.add,add_neg_cancel,W.V.zero]
  obtain ⟨f,hf,he,hc⟩ := h.2
  have h₀ : Grid (0 : Fin k → ℝ) := ⟨0,by ext; simp [integerRow]⟩
  refine ⟨0-f,h₀.sub hf,?_,?_⟩
  · rw [dotProduct_sub,dotProduct_zero,he]
    ring
  rw [Pi.sub_apply,Pi.zero_apply,hc]
  ring

theorem Run.join (h : Run W P p x i β u v r c)
    (h' : Run W P p x i β v a t₁ c₁) : Run W P p x i β u a (r+t₁) (c+c₁) := by
  refine ⟨?_,?_⟩
  · rw [W.V.add,h.1,h'.1]
  rw [show a-u = v-u+(a-v) by ring]
  exact h.2.join h'.2

end Chime
end Riding
end Defect
end PMix.Fixed
