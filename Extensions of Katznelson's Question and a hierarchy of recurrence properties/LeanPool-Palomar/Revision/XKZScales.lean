module
public import Katznelson.Hamming
public import Katznelson.Fibre
public import Revision.XCPKriz

/-! The example recalled in §1.1, independently of the transfer theorem.
Use separated integer scales. The high part of an address is an even
period of the selected coordinate; the low part costs less than one guard. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Set Filter Topology Function
open TopologicalSpace

def scale (p B : ℤ) (i : ℕ) := p * (2*B)^i
def low (p B : ℤ) (a : ℕ → ℤ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, a j * (B * scale p B j)

variable {p B : ℤ}

theorem next (p B : ℤ) (i : ℕ) : scale p B (i+1) = 2*B*scale p B i := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_dvd {i m : ℕ} (h : i ≤ m) : scale p B i ∣ scale p B m :=
  mul_dvd_mul_left _ (pow_dvd_pow _ h)

theorem bounds (hp : 0 < p) (hb : 1 ≤ B) (a : ℕ → ℤ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (m : ℕ) : 0 ≤ low p B a m ∧ low p B a m < scale p B m := by
  induction m with
  | zero => simpa [scale,low] using hp
  | succ n ih =>
    have hs : 0 < scale p B n := ih.1.trans_lt ih.2
    rw [low,sum_range_succ,← low,next]
    have hz := (ha n).1
    have hh := mul_le_mul_of_nonneg_right (ha n).2 (show 0 ≤ B * scale p B n by positivity)
    constructor
    · exact add_nonneg ih.1 (by positivity)
    · nlinarith [ih.2, mul_le_mul_of_nonneg_right hb hs.le]

theorem high (a : ℕ → ℤ) {i m : ℕ} (hi : i < m) :
    scale p B (i+1) ∣ low p B a m - low p B a (i+1) := by
  induction m,hi using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [low,sum_range_succ,← low,add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (scale_dvd hk) B) _)

theorem low_dvd (a : ℕ → ℤ) (m : ℕ) : p ∣ low p B a m := by
  exact dvd_sum fun i _ =>
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right p _) B) _

end Katznelson.Correspondence.Kriz
end
