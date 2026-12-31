module

public import PCoeff.LoftBalance
public import PCoeff.PrismParity

/-! # An exact integer statistic for the two orders of an orbit -/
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


def skewSum (p : Rows (Fin k)) : List (Fin k) → ℝ
  | [] => 0
  | i::U => p.jump (vector U) i + skewSum p U

theorem skew_stat (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a))
    (h : follows p x U a b) :
    skewSum p U + rank (p.iet x) U.length a b +
      rank (p.iet x) U.length (p.iet x a) a = U.length := by
  induction U generalizing a with
  | nil => simp [skewSum,rank]
  | cons i U ih =>
    have hb : (p.iet x)^[U.length] (p.iet x a) = b := ending h.2
    have hne : a ≠ b := by
      intro he
      have h₀ : 0 = (i::U).length := hi ((ending h).trans he.symm).symm
      simp at h₀
    have hc : probe a b + probe b a = 1 := by
      rcases lt_or_gt_of_ne hne with hh|hh
      · simp [probe,hh,hh.not_gt]
      simp [probe,hh,hh.not_gt]
    have he := chart_jump hp hx h.2 h.1
    change rank (p.iet x) U.length (p.iet x (p.iet x a)) (a + p.jump x i) = _ at he
    rw [show a + p.jump x i = p.iet x a from (hp.iet_apply hx h.1).symm] at he
    have ht := ih (next_inj hi) h.2
    have hl : rank (p.iet x) (U.length+1) (p.iet x a) a =
        rank (p.iet x) U.length (p.iet x a) a + probe a b := by
      rw [rank,Finset.sum_range_succ,hb,rank]
    rw [skewSum,List.length_cons,rank_succ,hl,Nat.cast_succ]
    linarith only [ht,he,hc]

end Loft
end Relay
end RankBand
end PMix.Fixed
