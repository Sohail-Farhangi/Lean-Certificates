module

public import PCoeff.BarCharge
public import PCoeff.BankAfter

/-! # Pricing any exposed end after induction -/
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


variable {y u : Fin k → ℝ}

def catchment (p : Rows (Fin k)) (x z : Fin k → ℝ) (w : Fin k) (s : ℝ) :=
  min (Suspend.up p z w) (dn p z w) * min (x w) |s|

theorem across (h : Walk p l q) (hp : p.Valid) (hs : Isolated q y w)
    (hz : z ∈ cone p) (h₀ : ∀ m, 0 < height p z m)
    (hw : Widths l x y) (v : Fin k → ℝ) (hc : Capped l y (undo l z) s u) :
    catchment q y (undo l z) w s ≤ height p z ⬝ᵥ x - value p x z v s +
        (u ⬝ᵥ gap s y - u ⬝ᵥ gap s x) := by
  have hh (m) : 0 < height q (undo l z) m := by
    rw [undo_height h hp]
    exact (h₀ m).trans_le (Traverse.Bank.increase l _ h₀ m)
  have hm := bar (h.valid hp) hs (undo_cone h hp hz) hh (h.width_iff.mp hw).1 s (undo l v)
  have he := travel h hp hw (by rw [cancel h]; exact hz) (undo l v) hc
  rw [cancel h,cancel h] at he
  rw [← transport_area h hp,← (h.width_iff.mp hw).2] at hm
  unfold catchment
  linarith only [hm,le_trans (le_abs_self _) he]

end Hinge

end Prism
end PMix.Fixed
