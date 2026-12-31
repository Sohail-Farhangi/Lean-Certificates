module

public import PCoeff.BarExpose
public import PCoeff.EdgeTravel
public import PCoeff.EdgeScale

/-! # Pricing a terminal discontinuity and a path to that cut -/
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


theorem bar (hp : p.Valid) (hs : Isolated p x w)
    (hz : z ∈ cone p) (h₀ : ∀ m, 0 < height p z m) (hx : ∀ i, 0 < x i)
    (s : ℝ) (v : Fin k → ℝ) :
    min (Suspend.up p z w) (dn p z w) * min (x w) |s| ≤
      height p z ⬝ᵥ x - value p x z v s := by
  have hm := exposed hp hx hs h₀ s v
  have h₁ := price hx hz (min_le_left (Suspend.up p z w) (dn p z w)) (min_le_right _ _) v s
  exact (mul_le_mul_of_nonneg_left hm (le_min (hz.1 _) (hz.2 _))).trans (le_sub_iff_add_le'.mpr h₁)

end Hinge

end Prism
end PMix.Fixed
