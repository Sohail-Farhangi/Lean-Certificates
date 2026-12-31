module

public import PCoeff.SprayCheap

/-! # The uncovered area decreases through any further induction -/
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


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}


variable {M₃ : List (Arrow (Fin k))}
open Matrix

theorem combine (M : List (Arrow (Fin k))) (z : Fin k → ℝ)
    (l : Fin k) (r : ℝ) (U : List (Fin k)) :
    volume.real (remote z l r (unfoldPath M U)) ≤
      Edge.cost (fun i ↦ volume.real (remote z l r (itinerary M i))) U := by
  induction U with
  | nil =>
    have he : ∀ v : Fin k → ℝ, Edge.cost v [] = 0 := by simp [Edge.cost,vector,PMix.Rauzy.visits,dotProduct]
    simp [unfoldPath,remote,he]
  | cons i U ih =>
    rw [show unfoldPath M (i::U) = itinerary M i ++ unfoldPath M U by simp [unfoldPath],
      show i::U = [i]++U from rfl,cost_add,cost_one]
    exact (stack ..).trans (add_le_add le_rfl ih)

theorem monotone (h : Walk p M₃ r₀) (hw : Widths M₃ x a₀)
    (M₀ : List (Arrow (Fin k))) (z : Fin k → ℝ) (l : Fin k) (r : ℝ) :
    remnant (M₀++M₃) a₀ z l r ≤ remnant M₀ x z l r := by
  let v : Fin k → ℝ := fun i ↦ volume.real (remote z l r (itinerary M₀ i))
  change _ ≤ x ⬝ᵥ v
  rw [(h.width_iff.mp hw).2,dotProduct_comm,dotProduct_mulVec,dotProduct_comm]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ ((h.width_iff.mp hw).1 i).le
  rw [itinerary_append]
  have he := combine M₀ z l r (itinerary M₃ i)
  rw [Edge.cost,transported,dotProduct_mulVec,vector_one,dotProduct_single,mul_one] at he
  exact he

end Spray
end Riding
end Defect
end PMix.Fixed
