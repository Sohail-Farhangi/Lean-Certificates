module

public import PCoeff.DellAlong

/-! # Interior points outside the defect respond to both shifts -/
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


namespace Dell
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

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}


theorem respond (Z : Floor W p x z d P) (hu : secure W P p x i s t 1 u) :
    Responsive W P x s t (L p x i+u) := by
  have hh (v : ℝ) (hv : v ∈ Ico 0 (x i)) : L p x i+v ∈ PMix.Rauzy.base x :=
    piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i (cell_piece hv)
  have h₀ := hu.echo Z le_rfl
  have h₁ := hu.flip.echo Z le_rfl
  simp only [Nat.cast_one,one_mul,Echo,← add_assoc] at h₀ h₁
  refine ⟨hh _ (hu.1.mem (by positivity)),⟨?_,h₀.2⟩,⟨?_,h₁.2⟩⟩
  · rw [add_assoc]; exact hh _ h₀.1
  rw [add_assoc]; exact hh _ h₁.1

theorem Responsive.bigger (h : Responsive W P a₀ s t a)
    (hw : Widths J x a₀) : Responsive W P x s t a := by
  have hs : PMix.Rauzy.base a₀ ⊆ PMix.Rauzy.base x := Ico_subset_Ico_right
    (Finset.sum_le_sum (fun i _ ↦ Edge.width_mono hw i))
  exact ⟨hs h.1,⟨hs h.2.1.1,h.2.1.2⟩,hs h.2.2.1,h.2.2.2⟩

end Dell
end Riding
end Defect
end PMix.Fixed
