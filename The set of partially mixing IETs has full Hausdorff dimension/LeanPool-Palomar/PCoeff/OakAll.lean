module

public import PCoeff.OakPayment
public import PCoeff.OakRim
public import PCoeff.LoftMirror

/-! # A uniform rim bound for reversal, in all dimensions at least four -/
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

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


open Prism.Shape Prism.Hinge

theorem Reflected.bound_all (hk : 4 ≤ k) (hp : Standard p) (hr : p.bottom = p.top.reverse)
    (hx : ∀ i, 0 < x i) (hi : Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hd : 0 < d) (f : Fin k → ℝ) : rim p x f (-d) ≤ d := by
  obtain ⟨_,hg⟩ := Reflected.payment hk hp hr hx hi hz hd
  exact head_bound_pay hp hx hz hd hg f

theorem Reflected.all_budget (hk : 4 ≤ k) (hp : Standard p) (hr : p.bottom = p.top.reverse) (hx : ∀ i, 0 < x i)
    (hi : Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (hs : s ≠ 0) (f : Fin k → ℝ) : Budget p x f s := by
  rcases lt_or_gt_of_ne hs with hh|hh
  · have hu := Reflected.bound_all hk hp hr hx hi hz (neg_pos.mpr hh) f
    rw [neg_neg] at hu
    unfold Budget
    rw [abs_of_neg hh]
    rw [rim,abs_of_neg hh] at hu
    have he := rim_both hp.1 hx f s
    rw [rim,abs_of_neg hh] at he
    exact ⟨hu,he.ge.trans hu⟩
  have h' : (turn p).bottom = (turn p).top.reverse := by
    change p.top = p.bottom.reverse
    rw [hr,List.reverse_reverse]
  have hu := Reflected.bound_all hk (Mirror.standard hp) h' hx hi (z:=-z)
    (by rw [Mirror.vertical]; exact hz) hh f
  rw [rim,Mirror.matched hp.1 hx,abs_neg,abs_of_pos hh] at hu
  have he := rim_both hp.1 hx f s
  rw [rim,abs_of_pos hh] at he
  unfold Budget
  rw [abs_of_pos hh]
  exact ⟨he.le.trans hu,hu⟩


end Loft
end Relay
end RankBand
end PMix.Fixed
