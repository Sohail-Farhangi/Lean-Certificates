module

public import PCoeff.BarAcross
public import PCoeff.InkOnly

/-! # Every letter in the class has an isolated displacement -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem isolation (hs : Solitary r) (hr : Standard r) (h : Reach r p)
    (hx : ∀ o, 0 < x o) (hz : ∀ o, 0 < height p z o) (w : Fin k) :
    Isolated p x w := by
  intro U a b hf he
  have hU := only hs hr h hx hz hf he
  rw [hU] at hf
  exact hf.1

variable {u : Fin k → ℝ}

theorem universal (hs : Solitary r) (hr : Standard r) (h : Walk r l q)
    (hz : z ∈ cone r) (h₀ : ∀ m, 0 < height r z m)
    (hw : Widths l x y) (v : Fin k → ℝ) (hc : Capped l y (undo l z) s u) (w : Fin k) :
    catchment q y (undo l z) w s ≤ height r z ⬝ᵥ x - value r x z v s +
        (u ⬝ᵥ gap s y - u ⬝ᵥ gap s x) := by
  have hh (m) : 0 < height q (undo l z) m := by
    rw [undo_height h hr.1]
    exact (h₀ m).trans_le (Traverse.Bank.increase l _ h₀ m)
  exact across h hr.1 (isolation hs hr ⟨l,h⟩ (h.width_iff.mp hw).1 hh w) hz h₀ hw v hc

end Ink

end Hinge

end Prism
end PMix.Fixed
