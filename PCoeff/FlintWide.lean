module

public import PCoeff.BankFloor
public import PCoeff.EdgeInset

/-! # Wide towers force visits starting and ending in their own label -/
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
open Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem wide (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hc : ∀ j, height p z j ≤ 1)
    (hh : 0 ≤ height q (undo M z) i)
    (hl : volumeLoss p x f s < height q (undo M z) i * (y i - |s|)) :
    ∃ a b, a ∈ piece q.top y i ∧ b ∈ piece q.top y i ∧ Match q y (undo M f) a b := by
  by_contra! hn
  have he : inset q.top y i s ⊆ (good q y (undo M f) s)ᶜ := by
    intro t ht hg
    exact hn _ _ (in_inset.mp ht).1 (in_inset.mp ht).2 hg.2.2
  have hv := Bank.floor_charge h hp hw hx hc inset_piece (fun _ ht ↦ in_inset.mp ht) he
  rw [inset,Real.volume_real_Ico,add_sub_add_left_eq_sub] at hv
  exact hl.not_ge ((mul_le_mul_of_nonneg_left (le_max_left _ _) hh).trans hv)

end Flint
end Harbor
end RankBand
end PMix.Fixed
