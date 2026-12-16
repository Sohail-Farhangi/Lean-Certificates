module
public import Katznelson.WeightedInk

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {p : ℕ} [NeZero p]

/-- The two nonzero barycentric weights of the period-p linear interpolant.
We include the zero weights to work with a single fixed table. -/
def hat (p : ℕ) (x : ℝ) (k : ZMod p) : ℝ :=
  (if k = (⌊x⌋:ZMod p) then 1-Int.fract x else 0) +
  (if k = ((⌊x⌋+1:ℤ):ZMod p) then Int.fract x else 0)

omit [NeZero p] in
theorem hat_pos (x : ℝ) (k : ZMod p) : 0 ≤ hat p x k := by
  unfold hat
  split_ifs <;> linarith [Int.fract_nonneg x,Int.fract_lt_one x]

theorem hat_mass (x : ℝ) : ∑ k : ZMod p, hat p x k = 1 := by
  simp [hat,sum_add_distrib]

theorem hat_le (x : ℝ) (k : ZMod p) : hat p x k ≤ 1 :=
  (single_le_sum (f := hat p x) (fun i _ => hat_pos _ i) (mem_univ k)).trans
    (hat_mass _).le

omit [NeZero p] in
theorem support {x : ℝ} {a : ZMod p} (h : hat p x a ≠ 0) :
    ∃ b : ℤ, |b| ≤ 1 ∧ a = ((⌊x⌋+b:ℤ):ZMod p) := by
  by_cases ha : a = (⌊x⌋:ZMod p)
  · exact ⟨0,by norm_num,by simpa using ha⟩
  exact ⟨1,by norm_num,by_contra fun hh => h (by simp only [hat,ite_eq_right ha,ite_eq_right hh,zero_add])⟩

omit [NeZero p] in
theorem peak (x : ℝ) : ∃ a : ZMod p, 1/2 ≤ hat p x a := by
  by_cases h : Int.fract x ≤ 1/2
  · exact ⟨⌊x⌋,by simp only [hat,ite_true]; split_ifs <;> linarith⟩
  exact ⟨↑(⌊x⌋+1),by simp only [hat,ite_true]; split_ifs <;> linarith⟩

end Katznelson.FiniteRotation.Table
end
