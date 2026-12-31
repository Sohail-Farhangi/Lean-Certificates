module

public import PCoeff.WeirCollision

/-! # Choosing shifts whose projected flight gets longer -/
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


namespace Weir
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


theorem forward_shift (hu : u ∈ lane p x l) (hv : v ∈ lane p x l)
    (he : v-u = s+j₁*p.jump x l) (hh : 0 ≤ s*p.jump x l) : (j₁:ℝ) ≤ 0 := by
  by_contra! h
  have h₁ : (1:ℝ) ≤ j₁ := by exact_mod_cast (show 1 ≤ j₁ from Int.add_one_le_of_lt (by exact_mod_cast h))
  have h₂ : |v-u| < |p.jump x l| := by
    rw [abs_lt]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  rcases le_or_gt 0 (p.jump x l) with hg|hg
  · rw [abs_of_nonneg hg] at h₂
    have hg' := (abs_nonneg _).trans_lt h₂
    have hs := nonneg_of_mul_nonneg_left hh hg'
    linarith only [(abs_lt.mp h₂).2,mul_le_mul_of_nonneg_right h₁ hg,he,hs]
  rw [abs_of_nonpos hg.le] at h₂
  have hs : s ≤ 0 := by
    by_contra! h₀
    exact hh.not_gt (mul_neg_of_pos_of_neg h₀ hg)
  linarith only [(abs_lt.mp h₂).1,mul_le_mul_of_nonpos_right h₁ hg.le,he,hs]

end Weir
end Riding
end Defect
end PMix.Fixed
