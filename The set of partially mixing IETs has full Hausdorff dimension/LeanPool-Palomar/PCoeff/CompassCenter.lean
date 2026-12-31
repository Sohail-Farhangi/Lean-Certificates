module

public import PCoeff.CompassSpan

/-! # Centers of reflected intersections -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


namespace Span
variable {P Q : Span}

def mid (P Q : Span) (L : ℝ) := (P.atLeft Q L + P.atRight Q L) / 2

theorem mid_swap (P Q : Span) (L : ℝ) : Q.mid P L = L - P.mid Q L := by
  have he : Q.atLeft P L = L - P.atRight Q L := by
    unfold atLeft atRight
    simp only [min_def,max_def]
    split_ifs <;> linarith
  have hf : Q.atRight P L = L - P.atLeft Q L := by
    unfold atLeft atRight
    simp only [min_def,max_def]
    split_ifs <;> linarith
  rw [mid,mid,he,hf]
  ring

theorem diagonal (P : Span) (L : ℝ) : 2 * P.mid P L = L := by
  linarith only [mid_swap P P L]

end Span

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
