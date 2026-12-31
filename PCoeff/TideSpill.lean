module

public import PCoeff.TideGrowth

/-! # The spill vanishes for already narrow winners -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism


theorem spill_short (h : 0 ≤ a) (h' : 0 ≤ b) (h₀ : a+b ≤ d) :
    spill a b d = 0 := by
  rw [spill,min_eq_left (by linarith : a ≤ d),min_eq_left (by linarith : b ≤ d),
    min_eq_left h₀,sub_self]

theorem spill_long (h : d ≤ a+b) :
    spill a b d = min (min a b) (min d (a+b-d)) := by
  rw [spill,min_eq_right h]
  rcases le_total a d with ha|ha <;> rcases le_total b d with hb|hb
  · rw [min_eq_left ha,min_eq_left hb,min_eq_right (by linarith : a+b-d ≤ d),
      min_eq_right (le_min (by linarith) (by linarith) : a+b-d ≤ min a b)]
  · rw [min_eq_left ha,min_eq_right hb,min_eq_left (ha.trans hb),
      min_eq_left (le_min ha (by linarith) : a ≤ min d (a+b-d))]
    ring
  · rw [min_eq_right ha,min_eq_left hb,min_eq_right (hb.trans ha),
      min_eq_left (le_min hb (by linarith) : b ≤ min d (a+b-d))]
    ring
  rw [min_eq_right ha,min_eq_right hb,min_eq_left (by linarith : d ≤ a+b-d),
    min_eq_right (le_min ha hb : d ≤ min a b)]
  ring

end Tide
end RankBand
end PMix.Fixed
