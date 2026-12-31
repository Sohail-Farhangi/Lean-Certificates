module

public import PCoeff.MeterGrid

/-! # Expected number of vertical grid samples in a measurable set -/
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


namespace Meter
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}



theorem mean (W : Axes μ) (ha : MeasurableSet A) (τ : ℝ) (m : ℕ) :
    Integrable (fun a ↦ ticks W A τ a m) μ ∧
    (∫ a, ticks W A τ a m ∂μ) = m * μ.real A := by
  let S (i : ℕ) := W.V.move ((i+1:ℝ)*τ) ⁻¹' A
  have hs (i) : MeasurableSet (S i) := ha.preimage (W.ver _).measurable
  have ht (i) : μ.real (S i) = μ.real A := (W.ver _).measureReal_preimage ha.nullMeasurableSet
  have he (a : X) : ticks W A τ a m =
      ∑ i ∈ Finset.range m, (S i).indicator (fun _ ↦ (1:ℝ)) a := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  have hi (i) : Integrable ((S i).indicator (fun _ ↦ (1:ℝ))) μ :=
    (integrable_const _).indicator (hs i)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  calc
    _ = ∑ _i ∈ Finset.range m, μ.real A := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (show (∫ a, (S i).indicator (fun _ ↦ (1:ℝ)) a ∂μ) = μ.real (S i)
        from integral_indicator_one (hs i)).trans (ht i)
    _ = _ := by simp

omit [IsFiniteMeasure μ] in
theorem cap (W : Axes μ) (A : Set X) (τ : ℝ) (q : X) (m : ℕ) :
    ticks W A τ q m ≤ m := by
  refine le_trans (b:=∑ _i ∈ Finset.range m, (1:ℝ))
    (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  simp only [Set.indicator]
  split <;> norm_num

end Meter
end Riding
end Defect
end PMix.Fixed
