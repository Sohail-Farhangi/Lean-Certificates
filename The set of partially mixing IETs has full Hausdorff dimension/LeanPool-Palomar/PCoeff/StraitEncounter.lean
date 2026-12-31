module

public import PCoeff.StraitFrequent

/-! # Finding two successful visits with a prescribed shift -/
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


theorem encounter [IsProbabilityMeasure μ] {A₀ : Set X}
    {D₁ D₂ : X → Prop} (W : Axes μ) (t : ℝ)
    (ha : μ.real A ≤ 1/4) (hb : μ.real A₀ ≤ 1/4)
    (hm : MeasurableSet A₀)
    (h₁ : ∀ᵐ q ∂μ, q ∉ A → D₁ q) (h₂ : ∀ᵐ q ∂μ, q ∉ A₀ → D₂ q) :
    ∃ q, D₁ q ∧ D₂ (W.V.move t q) := by
  by_contra h
  have hs : (univ : Set X) ≤ᵐ[μ] A ∪ W.V.move t ⁻¹' A₀ := by
    filter_upwards [h₁,(W.ver t).quasiMeasurePreserving.ae h₂] with q hq hq'
    intro _
    by_contra h₀
    exact h ⟨q,hq (fun hh ↦ h₀ (Or.inl hh)),hq' (fun hh ↦ h₀ (Or.inr hh))⟩
  have hl : μ.real (univ : Set X) ≤ μ.real (A ∪ W.V.move t ⁻¹' A₀) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hs)
  have h₀ := hl.trans (measureReal_union_le ..)
  rw [probReal_univ,(W.ver t).measureReal_preimage hm.nullMeasurableSet] at h₀
  linarith only [ha,hb,h₀]

end Strait
end Riding
end Defect
end PMix.Fixed
