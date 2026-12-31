module

public import PCoeff.WeirEdge

/-! # Difference of opposite shifts in the weighted coordinate -/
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


theorem gap (hx : Independent x) (ha : Lifted x f a a₁)
    (h : Lifted x f ((v+s)-w₁) b₁) (h' : Lifted x f ((v+-s)-w₂) b₂)
    (hu : w₁-u = s+j₁*a) (hv : w₂-u = -s+j₂*a)
    (hh : |w₁-w₂| ≤ |a|) (hs : 64*|a| ≤ |s|) (hA : 15*|a| ≤ 16*|a₁|) :
    9*|s| ≤ 5*|b₂-b₁| := by
  let m := j₁-j₂
  have he : (m:ℝ)*a = w₁-w₂-2*s := by
    unfold m
    rw [Int.cast_sub,sub_mul]
    linarith only [hu,hv]
  have h₀ := h'.sub h
  rw [show v+-s-w₂-(v+s-w₁) = (m:ℝ)*a by rw [he]; ring] at h₀
  have h₁ := h₀.unique hx (ha.multiple m)
  have h₂ := abs_sub_abs_le_abs_sub (2*s) (w₁-w₂)
  rw [abs_sub_comm (2*s),← he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h₂
  rw [h₁,abs_mul]
  linarith only [hs,hh,h₂,mul_le_mul_of_nonneg_left hA (abs_nonneg (m:ℝ)),abs_nonneg s]

end Weir
end Riding
end Defect
end PMix.Fixed
