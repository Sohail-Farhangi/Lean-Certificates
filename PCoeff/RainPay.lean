module

public import PCoeff.RainVolume

/-! # One large tower precludes confinement of all successful starts -/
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

namespace Rain
variable {F G : Set ℝ}


theorem pay_strip (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hz : ∀ i, height p z i ≤ 1)
    (hd : 0 ≤ d) (hn : 0 ≤ height q (undo M z) i)
    (ht : good q y (undo M f) (-d) ⊆ Ico t (t+d)) :
    height q (undo M z) i * (y i - 2*d) ≤ volumeLoss p x f (-d) := by
  let G := inset q.top y i (-d) \ Ico t (t+d)
  have hv : y i - 2*d ≤ volume.real G := by
    rw [show y i - 2*d = position q.top y i + y i - (position q.top y i + d) - d by ring]
    unfold G inset
    rw [abs_neg,abs_of_nonneg hd]
    exact gap_volume _ _ _ _ hd
  refine (mul_le_mul_of_nonneg_left hv hn).trans (Bank.floor_charge h hp hw hx hz
    (sdiff_subset.trans inset_piece) ?_ ?_)
  · exact fun _ hh ↦ in_inset.mp hh.1
  exact fun _ hh hg ↦ hh.2 (ht hg)

end Rain
end Harbor
end RankBand
end PMix.Fixed
