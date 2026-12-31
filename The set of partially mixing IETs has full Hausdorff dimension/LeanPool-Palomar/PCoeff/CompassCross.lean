module

public import PCoeff.CompassAlign

/-! # Testing whether a reflected overlap is cut at an endpoint -/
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

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}


def CrossesAt (P Q : Span) (L t : ℝ) := P.live t ∧ Q.live (L-t)

theorem crosses_at : CrossesAt P Q L t ↔ P.atLeft Q L < t ∧ t < P.atRight Q L := by
  simp only [CrossesAt,Span.live,Span.atLeft,Span.atRight,max_lt_iff,lt_min_iff]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;>
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem meet_of {t : ℝ} (h : P.atLeft Q L < t) (h' : t < P.atRight Q L) :
    P.meets Q L := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := crosses_at.mpr ⟨h,h'⟩
  exact ⟨by linarith,by linarith⟩

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
