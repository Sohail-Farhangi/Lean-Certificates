module

public import PCoeff.ChimeTransfer

/-! # Wrapping a displacement on an interval of one jump -/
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


theorem wrap (hg : 0 < |g|) (a s u : ℝ) :
    ∃ v ∈ Ico a (a+|g|), ∃ j : ℤ, v-u = s+j*g := by
  let j := ⌊(u+s-a)/|g|⌋
  have hl : (j:ℝ)*|g| ≤ u+s-a := (le_div_iff₀ hg).mp (Int.floor_le _)
  have hr : u+s-a < (j+1:ℝ)*|g| := (div_lt_iff₀ hg).mp (Int.lt_floor_add_one _)
  refine ⟨u+s-j*|g|,?_,?_⟩
  · constructor <;> linarith only [hl,hr]
  rcases le_total 0 g with h|h
  · exact ⟨-j,by rw [Int.cast_neg,abs_of_nonneg h]; ring⟩
  exact ⟨j,by rw [abs_of_nonpos h]; ring⟩

end Chime
end Riding
end Defect
end PMix.Fixed
