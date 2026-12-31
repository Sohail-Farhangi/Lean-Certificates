module

public import PCoeff.FennelBill
public import PCoeff.FennelCost

/-! # Large area in a separated target forces a wide switch -/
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

open Dell Dune


def rate (b : ℝ) := (2*b*b+16)*4

theorem budget (h : Fennel.Setting p x l |s|) (Z : Floor W p x z d P)
    (hA : Calibrated Z hm K) (hK : 0 ≤ K) (he : error W s t ≤ e)
    (hh : rate b*K*e < |s| * height p z l) (hi : I = selected W P p x l s t) :
    16*volume.real (Dell.rim p x l \ I) < |s| ∧
      2*b*b*volume.real (Dell.rim p x l \ I) < |p.jump x l| := by
  have h₀ := Fennel.bill Z hA hK he l
  rw [← hi] at h₀
  have h₁ : 0 ≤ 2*b*b := by nlinarith only [sq_nonneg b]
  have hb : (2*b*b+16)*volume.real (Dell.rim p x l \ I) < |s| := by
    apply lt_of_mul_lt_mul_right _ (Z.high l).le
    unfold rate at hh
    linarith only [hh,mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ 2*b*b+16 by linarith only [h₁])]
  have h₂ : 0 ≤ volume.real (Dell.rim p x l \ I) := measureReal_nonneg
  constructor <;> linarith only [h₂,hb,mul_nonneg h₁ h₂,h.lower,h.positive]

end Fennel
end Riding
end Defect
end PMix.Fixed
