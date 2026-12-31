module

public import PCoeff.BridgeWords

/-! # Open intervals and the elementary reflected overlap calculation -/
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


structure Span where
  lo : ℝ
  hi : ℝ
  lt : lo < hi

namespace Span

variable {P Q : Span}
def meets (P Q : Span) (L : ℝ) : Prop := P.lo + Q.lo < L ∧ L < P.hi + Q.hi

theorem meets.swap (h : P.meets Q L) : Q.meets P L := by
  simpa [meets,add_comm] using h

def live (P : Span) (x : ℝ) := P.lo < x ∧ x < P.hi

theorem center (P : Span) (L : ℝ) : P.meets P L ↔ P.live (L/2) := by
  unfold meets live
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

def atLeft (P Q : Span) (L : ℝ) := max P.lo (L-Q.hi)
def atRight (P Q : Span) (L : ℝ) := min P.hi (L-Q.lo)

theorem crosses (h : P.meets Q L) : P.atLeft Q L < P.atRight Q L := by
  obtain ⟨h₁,h₂⟩ := h
  rw [atLeft,atRight]
  exact max_lt (lt_min P.lt (by linarith)) (lt_min (by linarith) (by linarith [Q.lt]))

end Span

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
