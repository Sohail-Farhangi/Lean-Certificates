module

public import PCoeff.GlenThrough

/-! # Locate a vertical coordinate within a return word -/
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


theorem phase (z : Fin k → ℝ) (hy : y ∈ Ico 0 (Edge.cost z U)) :
    ∃ B j C, U = B ++ j::C ∧ y-Edge.cost z B ∈ Ico 0 (z j) := by
  induction U generalizing y with
  | nil =>
    have h₀ := hy.2
    simp only [show Edge.cost z [] = 0 by simp [Edge.cost,dotProduct,vector,PMix.Rauzy.visits]] at h₀
    exact (not_lt.mpr hy.1 h₀).elim
  | cons i U ih =>
    by_cases h : y < z i
    · refine ⟨[],i,U,rfl,?_⟩
      rw [show Edge.cost z [] = 0 by simp [Edge.cost,dotProduct,vector,PMix.Rauzy.visits],sub_zero]
      exact ⟨hy.1,h⟩
    have ha := hy.2
    rw [show i::U = [i]++U from rfl,Edge.cost_add,Edge.cost_one] at ha
    obtain ⟨B,j,C,hU,hb⟩ := ih (y:=y-z i)
      ⟨sub_nonneg.mpr (le_of_not_gt h),by linarith only [ha]⟩
    refine ⟨[i]++B,j,C,by rw [hU]; rfl,?_⟩
    rw [Edge.cost_add,Edge.cost_one,← sub_sub]
    exact hb

end Glen
end Riding
end Defect
end PMix.Fixed
