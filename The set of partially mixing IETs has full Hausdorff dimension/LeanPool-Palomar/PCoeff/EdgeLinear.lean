module

public import PCoeff.EdgeMissed

/-! # An elementary short-displacement estimate without surface charts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem linear_loss (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : Break p x i j)
    (hs : ∀ i, |s| ≤ x i) (hz : z ∈ cone p)
    (ha : 0 ≤ a) (hu : a ≤ Suspend.up p z j) (hd : a ≤ dn p z j) (v : Fin k → ℝ) :
    value p x z v s + a * |s| ≤ height p z ⬝ᵥ x := by
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (missed hp hx h hs v) ha)).trans
    (price hx hz hu hd v s)

end Edge

end PMix.Fixed
