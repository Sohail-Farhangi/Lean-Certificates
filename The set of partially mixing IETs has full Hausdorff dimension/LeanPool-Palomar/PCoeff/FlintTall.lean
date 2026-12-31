module

public import PCoeff.FlintFloors

/-! # The height in excess of the comparison time must be paid -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem tall (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hz : ∀ j, 0 < height p z j) (hc : ∀ j, height p z j ≤ 1)
    (ht : 0 ≤ height p z ⬝ᵥ f)
    (hl : missed p x f < (height q (undo M z) i - height p z ⬝ᵥ f) * y i) :
    InTower p M f i := by
  by_contra hn
  let a := height q (undo M z) i - height p z ⬝ᵥ f
  have ha : ⌈a⌉₊ ≤ (itinerary M i).length := Nat.ceil_le.mpr (by
    unfold a
    rw [← cost_label h hp]
    exact (sub_le_self _ ht).trans (Return.cost_cap hc _))
  have hb (n : ℕ) (h' : n < ⌈a⌉₊) : (n:ℝ) + height p z ⬝ᵥ f < height q (undo M z) i := by
    exact lt_sub_iff_add_lt.mp (Nat.lt_ceil.mp h')
  exact hl.not_ge ((mul_le_mul_of_nonneg_right (Nat.le_ceil a) ((h.width_iff.mp hw).1 i).le).trans
    (floors h hp hw hx hz hc ha hb hn))

end Flint
end Harbor
end RankBand
end PMix.Fixed
