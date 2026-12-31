module

public import PCoeff.PatrolCarry
public import PCoeff.MeterExpectation

/-! # An averaged lower bound for the required entry count -/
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


variable {E : Set X}

theorem expected [IsProbabilityMeasure μ] (W : Axes μ)
    (ha : MeasurableSet A) (hb : MeasurableSet E)
    (h : ∀ᵐ q ∂μ, q ∉ E → 3 ≤ ticks W A τ q N) :
    3 ≤ N*μ.real A + 3*μ.real E := by
  obtain ⟨h₁,h₂⟩ := mean W ha τ N
  have h₃ : Integrable (E.indicator (fun _ ↦ (3:ℝ))) μ :=
    (integrable_const _).indicator hb
  have h₄ := integral_mono_ae (integrable_const (μ:=μ) (3:ℝ)) (h₁.add h₃) (by
    filter_upwards [h] with q hh
    simp only [Pi.add_apply]
    by_cases hq : q ∈ E
    · rw [Set.indicator_of_mem hq]
      apply le_add_of_nonneg_left
      unfold ticks
      exact Finset.sum_nonneg fun _ _ ↦ by simp only [Set.indicator]; split <;> norm_num
    rw [Set.indicator_of_notMem hq,add_zero]
    exact hh hq)
  simp only [Pi.add_apply] at h₄
  rw [integral_add h₁ h₃,h₂,integral_const,integral_indicator hb,setIntegral_const] at h₄
  simp only [probReal_univ,smul_eq_mul,one_mul] at h₄
  linarith only [h₄]

end Alto
end Riding
end Defect
end PMix.Fixed
