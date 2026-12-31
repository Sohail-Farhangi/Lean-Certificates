module

public import PCoeff.OarEnds
public import PCoeff.OarStock

/-! # Uniqueness of the smallest possible pair of charges -/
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

variable {P Q : Span}


theorem Link.limits (h : Link p x P Q m n)
    (hc : Covers (p.iet x) m n P.hi P.lo (P.hi-P.lo) (∑ i, x i) c) :
    0 ≤ c ∧ 0 ≤ c + ((n:ℝ)-m) := by
  have hl := h.hi.1.trans h.hi.2.le
  have ht := hc _ ⟨le_rfl,hl⟩
  have hu := hc _ ⟨hl,le_rfl⟩
  rw [h.bounds.1,add_zero] at ht
  rw [h.full] at hu
  exact ⟨ht,hu⟩

theorem equal_fares (hα : 0 ≤ α ∧ 0 ≤ α+r) (hβ : 0 ≤ β ∧ 0 ≤ β+r)
    (hr : |r| = 1) (h : α+β+r=1) :
    α = β ∧ 2*α+r=1 ∧ (α=0 ∨ α=1) := by
  rcases le_total 0 r with he|he
  · rw [abs_of_nonneg he] at hr
    exact ⟨by linarith,by linarith,Or.inl (by linarith)⟩
  rw [abs_of_nonpos he] at hr
  exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
