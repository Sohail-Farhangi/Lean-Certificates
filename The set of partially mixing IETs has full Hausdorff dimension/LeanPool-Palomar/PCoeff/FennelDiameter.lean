module

public import PCoeff.DellObstruction

/-! # Lower bounding the surviving length around a good point -/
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


namespace Fennel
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

open Dell Dune


theorem full (hG : MeasurableSet G) (hd : 0 ≤ d) (ha : 0 ≤ a-d)
    (he : 4*share Gᶜ (Ico (a-d) (a+d)) ≤ d) :
    7*d ≤ 4*diameter G a d := by
  have h₀ := Dune.sum hG (show 0 ≤ 2*d by positivity) (a-d)
  rw [show a-d+2*d = a+d by ring] at h₀
  rw [diameter,← sub_eq_add_neg,Firth.interval hG ha (by linarith only [hd] : a-d ≤ a+d),
    add_sub_cancel_left,abs_of_nonneg (show 0 ≤ share G _ from measureReal_nonneg)]
  linarith only [he,h₀]

theorem diameter_le (hG : MeasurableSet G) (ha : 0 ≤ a-|s|)
    (hs : Ico (a-|s|) (a+|s|) ⊆ E)
    (he : 4*volume.real (E \ G) ≤ |s|) (hm : volume E ≠ ∞) :
    7*|s| ≤ 4*diameter G a s := by
  have hh : share Gᶜ (Ico (a-|s|) (a+|s|)) ≤ volume.real (E \ G) :=
    measureReal_mono (fun _ h ↦ ⟨hs h.2,h.1⟩) (measure_ne_top_of_subset sdiff_subset hm)
  have h₀ := full hG (abs_nonneg _) ha
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4)).trans he)
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h] at h₀ ⊢; exact h₀
  unfold diameter at h₀ ⊢
  rw [abs_of_nonpos h,neg_neg,abs_sub_comm] at h₀
  rwa [abs_of_nonpos h]

end Fennel
end Riding
end Defect
end PMix.Fixed
