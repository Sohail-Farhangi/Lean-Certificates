module

public import PCoeff.FerryApart

/-! # An equality of exit displacements forces nearby shifts -/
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


theorem nearby (hf : Bower.FreePair |a| |b|) (ha : 0 < |a|) (hb : 0 < |b|)
    (hu : u ∈ Ico g (g+|a|)) (hu' : v ∈ Ico g (g+|a|))
    (he : u-w₁ = s+j₁*a) (he' : a₁-w₂ = s+j₂*b)
    (hd : v-w₁ = t+j₃*a) (hd' : a₂-w₂ = t+j₄*b) (heq : a₁-u = a₂-v) :
    |s-t| < |a| := by
  have h : (↑(j₁-j₃):ℝ)*a = (↑(j₂-j₄):ℝ)*b := by
    rw [Int.cast_sub,Int.cast_sub]
    linarith only [he,he',hd,hd',heq]
  have h₀ := sub_eq_zero.mp (apart hf ha hb h).1
  subst j₁
  rw [show s-t = u-v by linarith only [he,hd],abs_lt]
  constructor <;> linarith only [hu.1,hu.2,hu'.1,hu'.2]

end Ferry
end Riding
end Defect
end PMix.Fixed
