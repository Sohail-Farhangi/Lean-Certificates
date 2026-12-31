module

public import PCoeff.FjordCopy

/-! # Before a split the terminal count fixes the translation -/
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


namespace Fjord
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


theorem keep (hs : Straight W P p x l r₀ a₀ j u v a r)
    (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hg : 4*|p.jump x l| ≤ x l) (hg' : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hu : u ∈ lane p x l) (hv : v ∈ lane p x l) (huv : u ≤ v)
    (ha : a ∈ lane r₀ a₀ j)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+a) 0) r c₁ c₂)
    (hy : Independent a₀) (hf' : Facing γ (L r₀ a₀ j) (R r₀ a₀ j))
    (hb : b ∈ lane r₀ a₀ j)
    (hc' : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+v) 0) (P (L r₀ a₀ j+b) 0) t c c₂)
    (he : a+(v-u) < top r₀ a₀ j) : a-u = b-v := by
  have ha' : a+(v-u) ∈ lane r₀ a₀ j :=
    ⟨ha.1.trans (le_add_of_nonneg_right (sub_nonneg.mpr huv)),he⟩
  have hh := hs.copy Z h hw Z₁ hl hg hg' hu hv ha hc ⟨huv,le_rfl⟩ (situated hg' ha')
  have h₀ := (Ferry.finish Z₁ hy hg' hf' ha' hb hh.2.2 hc'.2.2 hh.1 hc'.1).1
  linarith only [h₀]

end Fjord
end Riding
end Defect
end PMix.Fixed
