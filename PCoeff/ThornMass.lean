module

public import PCoeff.RankBound

/-! # Outer length of a set of limited breadth -/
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


theorem small (hs : 0 ≤ s) (hb : ∀ a ∈ G, 0 ≤ a)
    (hw : ∀ a ∈ G, ∀ b ∈ G, b-a < s) : volume.real G ≤ s := by
  rcases G.eq_empty_or_nonempty with rfl|hg
  · simpa using hs
  have hl : BddBelow G := ⟨0,fun a ha ↦ hb _ ha⟩
  have he : G ⊆ Icc (sInf G) (sInf G+s) := by
    intro b h
    refine ⟨csInf_le hl h,sub_le_iff_le_add.mp (le_csInf hg ?_)⟩
    intro a ha
    linarith only [hw a ha b h]
  refine (measureReal_mono he (isCompact_Icc.measure_lt_top.ne)).trans ?_
  rw [Real.volume_real_Icc,add_sub_cancel_left,max_eq_left hs]

end Rain
end Harbor
end RankBand
end PMix.Fixed
