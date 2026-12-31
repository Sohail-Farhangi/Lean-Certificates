module

public import PCoeff.FerryProject

/-! # Normalized price of the common exceptional strips -/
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


def price (K : ℝ) (N : ℕ) (e g A : ℝ) := 8*K*N*e*|g|/A

theorem bill (Z : Floor W p x z d P) (hA : Calibrated Z hm K) (hK : 0 ≤ K)
    (hg : 4*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hs : 4*(N*|s|) ≤ x i) (he : error W s t ≤ e) :
    volume.real (Gust.lanes W P p x i s t (x i/4) N) ≤
      price K N e (p.jump x i) (x i*height p z i) := by
  rw [price,le_div_iff₀ (mul_pos (Z.widths i) (Z.high i)),mul_comm]
  refine (Gust.relative Z hA hg' hg hs hK t).trans ?_
  gcongr

omit [MeasurableEq X] in
theorem finite_lanes (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (s t a : ℝ) (N : ℕ) :
    volume (Gust.lanes W P p x i s t a N) ≠ ∞ :=
  measure_ne_top_of_subset inter_subset_left measure_Ico_lt_top.ne

end Ferry
end Riding
end Defect
end PMix.Fixed
