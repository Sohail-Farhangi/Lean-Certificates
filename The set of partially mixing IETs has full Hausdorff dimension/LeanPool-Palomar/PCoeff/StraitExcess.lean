module

public import PCoeff.StraitSetting
public import PCoeff.AltoReady

/-! # Bounding the probability of a high exceptional count -/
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


namespace Strait
omit [MeasurableEq X]
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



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

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}


def excess (W : Axes μ) (A : Set X) (a K τ : ℝ) (N : ℕ) :=
  {q | N*a ≤ 24*K*ticks W A τ q N}

omit [IsFiniteMeasure μ] in
theorem excess_meas (W : Axes μ) (ha : MeasurableSet A) (a K τ : ℝ) (N : ℕ) :
    MeasurableSet (excess W A a K τ N) := by
  apply measurableSet_le measurable_const
  apply Measurable.const_mul
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_const.indicator ha).comp (W.ver _).measurable

theorem excess_bound (W : Axes μ) (ha : MeasurableSet A) (a : ℝ) (hK : 0 < K) (τ : ℝ)
    (hN : 0 < N) : a * μ.real (excess W A a K τ N) ≤ 24*K*μ.real A := by
  have hh := excess_meas W ha a K τ N
  obtain ⟨hi,he⟩ := Meter.mean W ha τ N
  have hf := hi.const_mul (24*K)
  have h := setIntegral_ge_of_const_le_real hh (measure_ne_top μ _)
    (c:=N*a) (f:=fun q ↦ 24*K*ticks W A τ q N) (fun _ h ↦ h) hf.integrableOn
  have h₁ := h.trans (setIntegral_le_integral hf (Eventually.of_forall (fun q ↦ by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
  rw [integral_const_mul,he] at h₁
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hN)
  linarith only [h₁]

end Strait
end Riding
end Defect
end PMix.Fixed
