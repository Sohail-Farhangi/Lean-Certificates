module
public import Katznelson.Hat

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {p : ℕ} [NeZero p]

theorem meet_low {x y : ℝ} (hxy : x ≤ y) :
    1 - (y-x) ≤ ∑ a : ZMod p, min (hat p x a) (hat p y a) := by
  have h0 (a : ZMod p) : 0 ≤ min (hat p x a) (hat p y a) :=
    le_min (hat_pos _ _) (hat_pos _ _)
  by_cases h : y-x < 1
  swap
  · exact (by linarith : 1-(y-x) ≤ 0).trans (sum_nonneg fun a _ => h0 a)
  have hl := Int.floor_le_floor hxy
  have hu : ⌊y⌋ ≤ ⌊x⌋+1 := by
    simpa only [Int.floor_add_intCast] using Int.floor_le_floor (show y ≤ x + ((1:ℤ):ℝ) by push_cast; linarith)
  rcases eq_or_lt_of_le hl with he|he
  · let d (a : ZMod p) :=
      (if a = (⌊x⌋:ZMod p) then 1-Int.fract y else 0) +
      (if a = ((⌊x⌋+1:ℤ):ZMod p) then Int.fract x else 0)
    have hd : ∑ a, d a = 1-(y-x) := by
      simp only [d,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,Int.fract,he]
      ring
    rw [← hd]
    apply sum_le_sum
    intro a _
    simp only [hat,d,Int.fract,he]
    split_ifs <;> exact le_min (by linarith) (by linarith)
  have heq : ⌊y⌋ = ⌊x⌋+1 := by omega
  apply le_trans _ (single_le_sum (f := fun a : ZMod p => min (hat p x a) (hat p y a))
    (fun a _ => h0 a) (mem_univ (⌊y⌋ : ZMod p)))
  have hfy := Int.floor_le y
  have hfx := Int.lt_floor_add_one x
  rw [heq,Int.cast_add,Int.cast_one] at hfy
  simp only [hat,Int.fract,heq,Int.cast_add,Int.cast_one,ite_true]
  split_ifs <;> exact le_min (by linarith) (by linarith)

theorem meet_mass (x y : ℝ) :
    1 - |x-y| ≤ ∑ a : ZMod p, min (hat p x a) (hat p y a) := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact meet_low h
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  simpa only [min_comm] using (meet_low (p := p) h)

end Katznelson.FiniteRotation.Table
end
