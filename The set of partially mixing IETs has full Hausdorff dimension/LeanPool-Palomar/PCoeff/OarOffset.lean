module

public import PCoeff.OarLimits
public import PCoeff.OarPositive

/-! # The common offset in the one-step exceptional case -/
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


structure Offset (T : ℝ → ℝ) (P Q : Span) (m n : ℕ) (c : ℝ) : Prop where
  hi : c = fare T P Q m n m P.hi
  lo : c = fare T P Q m n n P.lo
  gap : 2*c+((n:ℝ)-m)=1
  unit : c=0 ∨ c=1

theorem Link.offset (h : Link p x P Q m n) (hm : 0 < m) (hn : 0 < n)
    (hr : |(n:ℝ)-m|=1)
    (he : fare (p.iet x) P Q m n m P.hi +
      fare (p.iet x) P Q m n n P.lo + ((n:ℝ)-m) = 1) :
    ∃ c, Offset (p.iet x) P Q m n c := by
  cases m with
  | zero => contradiction
  | succ m =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨ha,hb⟩ := h.positive
      obtain ⟨h₁,h₂,h₃⟩ := equal_fares (h.limits ha) (h.limits hb) hr he
      exact ⟨_,rfl,h₁,h₂,h₃⟩

theorem Offset.other (h : Offset T P Q m n c) :
    c + ((n:ℝ) - m) = 1-c := by linarith only [h.gap]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
