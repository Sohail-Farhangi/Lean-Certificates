module

public import PCoeff.StraitEdge

/-! # Projecting an equal-count pair to its two integer corrections -/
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


theorem difference (hx : Independent x) (ha : Lifted x f a a₁) (hb : Lifted x f b a₂)
    (h : Lifted x f (v-u) b₁) (h' : Lifted x f (w₂-w₁) b₂)
    (hu : w₁-u = s+j₁*a) (hv : w₂-v = s+j₂*b) :
    b₂-b₁ = j₂*a₂-j₁*a₁ := by
  have h₀ := h'.sub h
  rw [show w₂-w₁-(v-u) = j₂*b-j₁*a by linarith only [hu,hv]] at h₀
  exact h₀.unique hx ((hb.multiple j₂).sub (ha.multiple j₁))

theorem gap (hs : 16*|a| ≤ |s|) (ht : 16*|b| ≤ |s|)
    (hu : w₁-u = s+j₁*a) (hv : w₂-v = s+j₂*b)
    (hu' : |w₁-u| ≤ |a|) (hv' : |w₂-v| ≤ |b|)
    (ha : |a| ≤ 2*|a₁|) (hb : 8*|a₂| ≤ |b|) :
    |s|/3 ≤ |j₂*a₂-j₁*a₁| := by
  have h₀ := abs_sub_abs_le_abs_sub s (w₁-u)
  rw [hu,show s-(s+j₁*a) = -(j₁*a) by ring,abs_neg] at h₀
  rw [← hu] at h₀
  have h₁ : |j₂*b| ≤ |w₂-v|+|s| := by
    rw [show j₂*b = (w₂-v)-s by rw [hv]; ring]
    exact abs_sub _ _
  have h₂ := abs_sub_abs_le_abs_sub (j₁*a₁) (j₂*a₂)
  rw [abs_sub_comm] at h₂
  rw [abs_mul] at h₀ h₁
  rw [abs_mul,abs_mul] at h₂
  linarith only [h₀,h₁,h₂,hu',hv',hs,ht,abs_nonneg s,
    mul_le_mul_of_nonneg_left ha (abs_nonneg (j₁:ℝ)),
    mul_le_mul_of_nonneg_left hb (abs_nonneg (j₂:ℝ))]

end Strait
end Riding
end Defect
end PMix.Fixed
