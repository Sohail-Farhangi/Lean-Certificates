module

public import PCoeff.DuneThick

/-! # Discarding cells of low density costs at most twice the original loss -/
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


namespace Dune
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

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}


theorem cell (hG : MeasurableSet G) (he : 0 ≤ ε) (s : ℝ) :
    ∃ D, MeasurableSet D ∧ D ⊆ G ∩ Ico s (s+ε) ∧ Thick D ε ∧
      ε ≤ volume.real D + 2*share Gᶜ (Ico s (s+ε)) := by
  have h := Dune.sum hG he s
  rcases le_or_gt ε (2*share G (Ico s (s+ε))) with hh|hh
  · refine ⟨_,hG.inter measurableSet_Ico,Subset.rfl,?_,?_⟩
    · intro a ha
      have ht : G ∩ Ico s (s+ε) ⊆ Ico (a-ε) (a+ε) := by
        intro v hv
        constructor <;> linarith only [ha.2.1,ha.2.2,hv.2.1,hv.2.2]
      rw [share,inter_eq_self_of_subset_left ht]
      exact hh
    exact h.ge.trans (add_le_add le_rfl (by
      rw [two_mul]
      exact le_add_of_nonneg_left measureReal_nonneg))
  exact ⟨∅,MeasurableSet.empty,empty_subset _,by simp [Thick],by
    rw [measureReal_empty]
    linarith only [h,hh]⟩

end Dune
end Riding
end Defect
end PMix.Fixed
