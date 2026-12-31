module

public import PCoeff.RowPlaced

/-! # Computing the offset for a separated pair -/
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

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


theorem Placed.offset (h : Placed p x P Q U.length V.length L)
    (hl : Link p x P Q U.length V.length)
    (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (hn : |(V.length:ℝ)-U.length|=1) (hs : skewSum p V - skewSum p U = 1) :
    ∃ c, Offset (p.iet x) P Q U.length V.length c := by
  have h₁ : Foreign (p.iet x) U.length P.hi P.lo :=
    fun j hj ↦ (h.far 0 (Nat.zero_le _) (j+1) hj).symm
  have h₂ : Foreign (p.iet x) V.length P.lo Q.hi := by
    rw [← h.high.last]
    exact fun i hi ↦ h.far (i+1) hi _ le_rfl
  have h₃ : P.lo ≠ Q.hi := by
    rw [← h.high.last]
    exact h.far 0 (Nat.zero_le _) _ le_rfl
  have he := divided hl.valid.1 hl.pos hu hv h.high.positive h.low.positive
    h.high.inject h.low.inject hj h₁ h₂ h₃
  exact hl.offset h.high.positive h.low.positive hn (he.symm.trans hs)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
