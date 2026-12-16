module
public import Katznelson.BiasMass

/-! The integral displacement lattice, with the word length for signed generator moves. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I]

def length (v : I → ℤ) : ℕ := ∑ i, (v i).natAbs

@[simp] theorem len_zero : length (0 : I → ℤ) = 0 := by simp [length]
theorem len_one (v : I → ℤ) (i : I) : (v i).natAbs ≤ length v :=
  single_le_sum (f:=fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem length_pos {v : I → ℤ} (h : v ≠ 0) : 0 < length v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hi) (len_one v i)

theorem length_add (v w : I → ℤ) : length (v+w) ≤ length v + length w := by
  unfold length
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le _ _

@[simp] theorem length_neg (v : I → ℤ) : length (-v) = length v := by simp [length]

theorem length_sub (v w : I → ℤ) : length (v-w) ≤ length v + length w := by
  simpa only [sub_eq_add_neg,length_neg] using length_add v (-w)

variable [DecidableEq I]

theorem length_single (i : I) (z : ℤ) :
    length (Pi.single i z : I → ℤ) = z.natAbs := by
  unfold length
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ h
  simp [Pi.single_eq_of_ne h]

theorem drop {v : I → ℤ} {i : I} (h : v i ≠ 0) :
    length (v - Pi.single i (v i).sign) + 1 = length v := by
  unfold length
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _
    (fun j => (v j).natAbs) (mem_univ i)]
  have he : ∀ j ∈ univ.erase i,
      ((v - Pi.single i (v i).sign : I → ℤ) j).natAbs = (v j).natAbs := by
    intro j hj
    simp [Pi.single_eq_of_ne (mem_erase.mp hj).1]
  rw [sum_congr rfl he,Pi.sub_apply,Pi.single_eq_same]
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [Int.sign_eq_neg_one_of_neg h']; omega
  rw [Int.sign_eq_one_of_pos h']; omega

end Katznelson.Channels
end
