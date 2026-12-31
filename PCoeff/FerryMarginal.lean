module

public import PCoeff.FerryTrapped

/-! # A common space of endpoints with controlled marginals -/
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


namespace Ferry
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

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

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {C₀ : Set Ω} {ξ η : Ω → ℝ}


def marginal (ν : Measure Ω) (C₀ : Set Ω) (ξ : Ω → ℝ) (b : ℝ) :=
  ∀ E : Set ℝ, MeasurableSet E → volume E ≠ ∞ →
    ν.real (C₀ ∩ ξ ⁻¹' E) ≤ b * volume.real E

theorem marginals (hC : ν C₀ ≠ ∞) (h₁ : marginal ν C₀ ξ a₁) (h₂ : marginal ν C₀ η a₂)
    (hG : MeasurableSet G) (hF : MeasurableSet F) (hg : volume G ≠ ∞) (hf : volume F ≠ ∞)
    (h : ∀ p ∈ C₀, ξ p ∈ G ∨ η p ∈ F) :
    ν.real C₀ ≤ a₁*volume.real G + a₂*volume.real F := by
  have he : C₀ ⊆ (C₀ ∩ ξ ⁻¹' G) ∪ (C₀ ∩ η ⁻¹' F) := by
    intro p hp
    exact (h p hp).imp (fun h ↦ ⟨hp,h⟩) (fun h ↦ ⟨hp,h⟩)
  have hv := measureReal_mono (μ:=ν) he
    (measure_ne_top_of_subset (union_subset inter_subset_left inter_subset_left) hC)
  exact hv.trans ((measureReal_union_le ..).trans (add_le_add (h₁ _ hG hg) (h₂ _ hF hf)))

theorem translate (C₀ : Set ℝ) (r : ℝ) :
    marginal volume C₀ (· + r) 1 := by
  intro E _ hE
  rw [one_mul]
  have h : volume ((· + r) ⁻¹' E) ≠ ∞ := by rwa [measure_preimage_add_right]
  refine (measureReal_mono inter_subset_right h).trans_eq ?_
  rw [measureReal_def,measureReal_def,measure_preimage_add_right]

end Ferry
end Riding
end Defect
end PMix.Fixed
