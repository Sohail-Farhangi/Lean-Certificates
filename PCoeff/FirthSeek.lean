module

public import PCoeff.FirthCut

/-! # The first target hit before crossing a specified cut -/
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


namespace Firth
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


def seek (T : ℝ → ℝ) (I D : Set ℝ) :=
  {a | ∃ n : ℕ, T^[n] a ∈ D ∧ ∀ m < n, T^[m] a ∉ I}

theorem seek_meas (hT : Measurable T) (hI : MeasurableSet I) (hD : MeasurableSet D) :
    MeasurableSet (seek T I D) := by
  have he : seek T I D = ⋃ n : ℕ, (T^[n] ⁻¹' D) ∩ ⋂ m < n, T^[m] ⁻¹' Iᶜ := by
    ext a
    simp [seek]
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (hD.preimage (hT.iterate n)).inter
    (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hI.compl.preimage (hT.iterate m))

theorem seek_step : a ∈ seek T I D ↔ a ∈ D ∨ a ∉ I ∧ T a ∈ seek T I D := by
  constructor
  · rintro ⟨n,hn,h⟩
    cases n with
    | zero => exact Or.inl hn
    | succ n =>
      rw [Function.iterate_succ_apply] at hn
      exact Or.inr ⟨h 0 (by omega),n,hn,fun m hm ↦ by
        simpa only [Function.iterate_succ_apply] using h (m+1) (by omega)⟩
  rintro (ha|⟨ha,n,hn,h⟩)
  · exact ⟨0,ha,by simp⟩
  refine ⟨n+1,by rwa [Function.iterate_succ_apply],?_⟩
  rintro (_|m) hm
  · exact ha
  rw [Function.iterate_succ_apply]
  exact h m (by omega)

end Firth
end Riding
end Defect
end PMix.Fixed
