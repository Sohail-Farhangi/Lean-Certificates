module

public import PCoeff.FjordCopy

/-! # The far edge of the second strip is a single extra mark -/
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


theorem edge (hs : Straight W P p x l r₀ a₀ j u v a r)
    (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hg : 4*|p.jump x l| ≤ x l) (hg' : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hu : u ∈ lane p x l) (hv : v ∈ lane p x l)
    (ha : a ∈ lane r₀ a₀ j)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+a) 0) r c₁ c₂)
    (he : top r₀ a₀ j ≤ a+(v-u)) :
    BarrierAt W P p x z l β r₀ a₀ j c₁ N u v := by
  let w := u+(top r₀ a₀ j-a)
  have ha' : a < top r₀ a₀ j := ha.2
  have hw' : w ∈ Ioc u v :=
    ⟨lt_add_of_pos_right _ (sub_pos.mpr ha'),by unfold w; linarith only [he]⟩
  have hh : a+(w-u) = top r₀ a₀ j := by unfold w; ring
  have ht : top r₀ a₀ j ∈ Ico 0 (a₀ j) := by
    have hh₀ := Z₁.widths j
    unfold top
    constructor <;> linarith only [hh₀,hg',abs_nonneg (r₀.jump a₀ j)]
  have h₀ := hs.copy Z h hw Z₁ hl hg hg' hu hv ha hc ⟨hw'.1.le,hw'.2⟩ (by rwa [hh])
  rw [hh] at h₀
  exact ⟨none,w,⟨⟨hu.1.trans hw'.1.le,hw'.2.trans_lt hv.2⟩,h₀.2.1,r,h₀.1⟩,hw'⟩

end Fjord
end Riding
end Defect
end PMix.Fixed
