module

public import PCoeff.OarLink

/-! # Equality of past and future visit counts at each stage -/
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


def depth (T : ℝ → ℝ) (P : Span) (m n : ℕ) (c t : ℝ) :=
  c + delta T n m P.lo P.hi t

def ticket (T : ℝ → ℝ) (Q : Span) (a : ℝ) (m i : ℕ) :=
  pay T Q.hi (Q.hi-Q.lo) (T^[i] a) (m-i)

theorem Link.through (h : Link p x P Q m n) (hy : y ∈ base x) (j : ℕ) :
    delta (p.iet x) n m P.lo P.hi ((p.iet x)^[j] y) +
        pay (p.iet x) Q.hi (Q.hi-Q.lo) y j =
      delta (p.iet x) n m P.lo P.hi y + pay (p.iet x) P.hi (P.hi-P.lo) y j := by
  induction j with
  | zero => simp [pay]
  | succ j ih =>
    have hs := h.step ((h.valid.1.iet_mapsTo h.pos).iterate j hy)
    simp only [pay,Finset.sum_range_succ,Function.iterate_succ_apply'] at ih ⊢
    linarith only [ih,hs]

theorem Link.depth_eq (h : Link p x P Q m n) (hy : y ∈ base x)
    (hc : c = fare (p.iet x) P Q m n l y) (hj : j ≤ l) :
    depth (p.iet x) P m n c ((p.iet x)^[j] y) =
      pay (p.iet x) P.hi (P.hi-P.lo) y j + ticket (p.iet x) Q y l j := by
  have he := pay_add (p.iet x) Q.hi (Q.hi-Q.lo) y j (l-j)
  rw [Nat.add_sub_of_le hj] at he
  rw [depth,hc,fare,ticket]
  linarith only [h.through hy j,he]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
