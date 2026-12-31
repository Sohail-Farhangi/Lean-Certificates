module

public import PCoeff.GlenThrough
public import PCoeff.GustRepeats

/-! # A middle window for repeated fresh visits -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


def Fresh (b g : ℝ) := {v ∈ Ico 0 b | v-g ∉ Ico 0 b}

theorem middle (hg : 0 < |g|) (hw : 8*|g| ≤ b) (he : 8*e ≤ b) :
    ∃ m : ℕ, b ≤ 8*(m:ℝ)*|g| ∧ ∀ v ∈ Fresh b g, ∀ n : ℕ, n < m →
      room b e (v+((m+n:ℕ):ℝ)*g) := by
  obtain ⟨m,h₁,h₂⟩ := repeats hg (show 4*|g| ≤ b/2 by linarith only [hw])
  refine ⟨m,by linarith only [h₁],?_⟩
  rintro v ⟨hv,hz⟩ n hn
  have hl := mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ ↑(m+n:ℕ) by exact_mod_cast
    (Nat.le_add_right m n)) hg.le
  have ht := mul_lt_mul_of_pos_right (show (↑(m+n:ℕ):ℝ) < m+m by exact_mod_cast
    (Nat.add_lt_add_left hn m)) hg
  rw [Set.mem_Ico,not_and_or] at hz
  rcases hz with h|h
  · have hp : 0 ≤ g := by linarith only [hv.1,h]
    rw [abs_of_nonneg hp] at hw h₁ h₂ hl ht
    constructor <;> linarith only [hv.1,h,h₁,h₂,hl,ht,hw,he]
  have hp : g ≤ 0 := by linarith only [hv.2,h]
  rw [abs_of_nonpos hp] at hw h₁ h₂ hl ht
  constructor <;> linarith only [hv.2,h,h₁,h₂,hl,ht,hw,he]

end Glen
end Riding
end Defect
end PMix.Fixed
