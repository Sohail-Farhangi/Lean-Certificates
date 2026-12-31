module

public import PCoeff.CutRim

/-! # The cost of all but one flag on a row -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


def billRow (x z : Fin k → ℝ) (d : ℝ) :=
  ∑ j, z j * min (x j) d

theorem row_payment (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 ≤ z i)
    (hc : ∀ i, z i ≤ K) (hd : 0 ≤ d) (G : Set ℝ) (A : List (Fin k)) :
    billRow x z d ≤ tally Gᶜ A x z + K * heads G A x d := by
  rw [tally,heads,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := mul_le_mul_of_nonneg_left (head_deficit (A:=A) hd (hx j) G) (hz j)
  rw [mul_add,add_comm] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc j) measureReal_nonneg))

def minimumBill (p : Rows (Fin k)) (x z : Fin k → ℝ) (d : ℝ) :=
  ∑ j, height p z j * min (x j) d

theorem payment (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (ha : ∀ i, Suspend.up p z i ≤ a) (hb : ∀ i, dn p z i ≤ b)
    (f : Fin k → ℝ) (s : ℝ) :
    minimumBill p x z |s| ≤ height p z ⬝ᵥ x - value p x z f s + (a+b) * rim p x f s := by
  have ht := row_payment hx hz.1 ha (abs_nonneg s) (good p x f s) p.top
  have hl := row_payment hx hz.2 hb (abs_nonneg s) (good p x f s) p.bottom
  rw [← rim_both hp hx] at hl
  have he := weight_compl (meas_good p x f s) p hx z
  have hn : minimumBill p x z |s| =
      billRow x (Suspend.up p z) |s| + billRow x (dn p z) |s| := by
    simp only [minimumBill,billRow,height_eq,add_mul,Finset.sum_add_distrib]
  rw [hn,value]
  unfold Edge.weight at he ⊢
  unfold rim at hl ⊢
  linarith only [ht,hl,he]

end RankBand

end PMix.Fixed
