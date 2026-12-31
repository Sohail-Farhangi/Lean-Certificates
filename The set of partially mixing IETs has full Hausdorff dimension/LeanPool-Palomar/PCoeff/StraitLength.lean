module

public import PCoeff.StraitLift

/-! # The weighted coordinate is increasing and one-Lipschitz -/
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


theorem length_interval (hG : MeasurableSet G) (ha : 0 ≤ a) (hab : a ≤ b) :
    lengthTo G b-lengthTo G a ∈ Icc 0 (b-a) := by
  rw [Firth.interval hG ha hab,add_sub_cancel_left]
  exact ⟨measureReal_nonneg,
    (measureReal_mono inter_subset_right (measure_Ico_lt_top.ne : volume (Ico a b) ≠ ∞)).trans_eq
      (by rw [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)])⟩

theorem lip (hG : MeasurableSet G) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |lengthTo G b-lengthTo G a| ≤ |b-a| := by
  rcases le_total a b with h|h
  · obtain ⟨h₁,h₂⟩ := length_interval hG ha h
    rw [abs_of_nonneg h₁]
    exact h₂.trans (le_abs_self _)
  obtain ⟨h₁,h₂⟩ := length_interval hG hb h
  rw [abs_sub_comm,abs_of_nonneg h₁,abs_sub_comm b a]
  exact h₂.trans (le_abs_self _)

end Strait
end Riding
end Defect
end PMix.Fixed
