module

public import PCoeff.EdgeTravel
public import PCoeff.EdgeSole

/-! # A unique short piece permits only one correction -/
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



variable {s c d : ℝ} {v : Fin k → ℝ}


theorem sole_bound (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (hi : ∀ j, j ≠ i → |s| ≤ y j) (v : Fin k → ℝ) :
    |value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) s - value q y z v s| ≤
      |z i| * gap s y i := by
  have he := travel h hp hw hz v (thin_price h (h.width_iff.mp hw).1 hi z)
  rw [single_dotProduct,single_dotProduct] at he
  exact he.trans (sub_le_self _ (mul_nonneg (abs_nonneg _) (gap_nn _ _ _)))

end Edge
end PMix.Fixed
