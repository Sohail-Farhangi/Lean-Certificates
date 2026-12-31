module

public import PCoeff.StraitGap

/-! # An elementary estimate for the size of the shifted displacement -/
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


theorem price (hG : MeasurableSet G)
    (hu : 0 ≤ u) (hw : 0 ≤ w₁) (hv : 0 ≤ v) (hw' : 0 ≤ w₂)
    (hu' : 16*|w₁-u| ≤ |s|) (hv' : 16*|w₂-v| ≤ |s|)
    (h : |lengthTo G v-lengthTo G u-b₁| ≤ e)
    (h' : |lengthTo G w₂-lengthTo G w₁-b₂| ≤ e)
    (hd : |s|/3 ≤ |b₂-b₁|) : |s| ≤ 10*e := by
  have ha := (abs_le.mp (lip hG hu hw))
  have hb := (abs_le.mp (lip hG hv hw'))
  rw [abs_le] at h h'
  rcases le_total b₁ b₂ with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hd
    linarith only [h.2,h'.1,hd,ha.1,hb.2,hu',hv',abs_nonneg s]
  rw [abs_of_nonpos (sub_nonpos.mpr he)] at hd
  linarith only [h.1,h'.2,hd,ha.2,hb.1,hu',hv',abs_nonneg s]

theorem close (ha : u ∈ lane p x l) (hb : v ∈ lane p x l) :
    |(L p x l+v)-(L p x l+u)| ≤ |p.jump x l| := by
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end Strait
end Riding
end Defect
end PMix.Fixed
