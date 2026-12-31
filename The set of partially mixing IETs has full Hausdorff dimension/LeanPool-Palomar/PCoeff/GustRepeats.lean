module

public import PCoeff.GustLanes

/-! # Counting repeats across the middle half of a wide column -/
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


namespace Gust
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


theorem repeats (hg : 0 < g) (hw : 4*g ≤ a) :
    ∃ M : ℕ, a ≤ 4*(M:ℝ)*g ∧ M*g ≤ a/2 := by
  have ha : 0 ≤ a/2/g := div_nonneg (by linarith only [hg,hw]) hg.le
  let m := ⌊a/2/g⌋₊
  have ht : a/2 < ((m:ℝ)+1)*g := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  exact ⟨m,by linarith only [hw,ht],(le_div_iff₀ hg).mp (Nat.floor_le ha)⟩

theorem central_room (hw : 4*g ≤ a) (he : 4*ε ≤ a)
    (hu : u ∈ Ico (a/4) (a/4+g)) : room a ε u := by
  exact ⟨by linarith only [he,hu.1],by linarith only [hw,he,hu.1,hu.2]⟩

end Gust
end Riding
end Defect
end PMix.Fixed
