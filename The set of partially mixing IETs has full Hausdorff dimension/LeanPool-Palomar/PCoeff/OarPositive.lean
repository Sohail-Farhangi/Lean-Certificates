module

public import PCoeff.OarEnds
public import PCoeff.OarStock

/-! # Nonnegative profiles from the two endpoint charges -/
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


theorem start_eq (hc : c = fare T P Q m n l y) :
    stock T P m n c y = ticket T Q y l 0 - band P.hi (P.hi-P.lo) y := by
  rw [stock,shade,hc,fare,ticket,Function.iterate_zero_apply,Nat.sub_zero]
  ring

theorem Link.positive (h : Link p x P Q (m+1) (n+1)) :
    Covers (p.iet x) (m+1) (n+1) P.hi P.lo (P.hi-P.lo) (∑ i, x i)
      (fare (p.iet x) P Q (m+1) (n+1) (m+1) P.hi) ∧
    Covers (p.iet x) (m+1) (n+1) P.hi P.lo (P.hi-P.lo) (∑ i, x i)
      (fare (p.iet x) P Q (m+1) (n+1) (n+1) P.lo) := by
  obtain ⟨h₀,⟨r,h₁,h₂,h₃⟩,⟨s,h₄,h₅,h₆⟩⟩ := h.bounds
  have hd := sub_nonneg.mpr P.lt.le
  constructor
  · intro t ht
    refine from_right (next_inj h.hi_inj) ?_ ?_ h₀ h₁ h₃ h₂ ht.1
    · intro j hj
      rw [← stock,h.stock_eq h.hi rfl (by omega : j+1 ≤ m+1)]
      exact (ticket_one h.endpoints.1 (Nat.succ_lt_succ hj)).trans
        (le_add_of_nonneg_left (pay_nn _ hd _ _ _))
    rw [← stock,start_eq rfl,band_on (by rw [sub_sub_cancel]; exact P.lt) le_rfl]
    exact sub_nonneg.mpr (ticket_one h.endpoints.1 (Nat.succ_pos _))
  intro t ht
  refine from_left ?_ ?_ h₄ h₆ h₅ ht.2
  · intro j hj
    rw [← stock,h.stock_eq h.lo rfl (by omega : j+1 ≤ n+1)]
    exact add_nonneg (pay_nn _ hd _ _ _) (ticket_nn ..)
  rw [← stock,start_eq rfl,band,sub_sub_cancel,probe,probe,ite_eq_right (lt_irrefl _),
    ite_eq_right P.lt.not_gt,sub_zero,sub_zero]
  exact ticket_nn ..

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
