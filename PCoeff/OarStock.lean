module

public import PCoeff.OarDepth

/-! # The rank available at the next change of layers -/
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


def stock (T : ℝ → ℝ) (P : Span) (m n : ℕ) (c t : ℝ) :=
  c + shade T m n P.hi P.lo (P.hi-P.lo) t

theorem Link.stock_eq (h : Link p x P Q m n) (hy : y ∈ base x)
    (hc : c = fare (p.iet x) P Q m n l y) (hj : j+1 ≤ l) :
    stock (p.iet x) P m n c ((p.iet x)^[j+1] y) =
      pay (p.iet x) P.hi (P.hi-P.lo) y j + ticket (p.iet x) Q y l (j+1) := by
  have he := h.depth_eq hy hc hj
  have hp : pay (p.iet x) P.hi (P.hi-P.lo) y (j+1) =
      pay (p.iet x) P.hi (P.hi-P.lo) y j +
      band P.hi (P.hi-P.lo) ((p.iet x)^[j+1] y) := Finset.sum_range_succ _ _
  rw [stock,shade,← add_sub_assoc,← depth,he,hp]
  ring

theorem ticket_nn (T : ℝ → ℝ) (Q : Span) (y : ℝ) (l j : ℕ) : 0 ≤ ticket T Q y l j :=
  pay_nn T (sub_nonneg.mpr Q.lt.le) _ _ _

theorem ticket_one (he : T^[l] y = Q.hi) (hj : j < l) : 1 ≤ ticket T Q y l j := by
  obtain ⟨w,hw⟩ : ∃ w, l-j=w+1 := ⟨l-j-1,by omega⟩
  have ht := pay_tail (sub_nonneg.mpr Q.lt.le) (Nat.zero_le w) T Q.hi (T^[j] y)
  rw [← Function.iterate_add_apply,show w+1+j=l by omega,he,
    band_on (by rw [sub_sub_cancel]; exact Q.lt) le_rfl] at ht
  rw [ticket,hw]
  simpa [pay] using ht

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
