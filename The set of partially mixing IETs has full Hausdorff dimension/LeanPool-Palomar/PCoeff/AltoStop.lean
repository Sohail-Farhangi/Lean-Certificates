module

public import PCoeff.AltoContains

/-! # Stop at the first arrival at the target base -/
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


namespace Alto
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


theorem stop (h : follows p x U a b) (hb : b ∈ piece p.top x j) (hz : ∀ i, 0 < z i) :
    ∃ V c, follows p x V a c ∧ c ∈ piece p.top x j ∧ j ∉ V ∧
      Edge.cost z V ≤ Edge.cost z U := by
  induction U generalizing a with
  | nil => exact ⟨[],_,h,hb,by simp,le_rfl⟩
  | cons i U ih =>
    rw [follows] at h
    by_cases hi : j = i
    · subst i
      refine ⟨[],_,rfl,h.1,by simp,?_⟩
      rw [show Edge.cost z [] = 0 by simp [Edge.cost,dotProduct,vector,Rauzy.visits]]
      exact Edge.cost_nn hz _
    obtain ⟨V,c,h₀,hc,hj,hl⟩ := ih h.2
    refine ⟨i::V,c,⟨h.1,h₀⟩,hc,by simp [hi,hj],?_⟩
    rw [show i::V = [i]++V from rfl,show i::U = [i]++U from rfl,
      Edge.cost_add,Edge.cost_add]
    exact add_le_add le_rfl hl

end Alto
end Riding
end Defect
end PMix.Fixed
