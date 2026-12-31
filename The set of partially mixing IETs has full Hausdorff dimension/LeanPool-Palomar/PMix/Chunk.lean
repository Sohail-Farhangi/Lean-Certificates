module

public import PMix.PrefixDrift

/-! # Keeping given matrix products when blocking symbols -/
@[expose] public section
noncomputable section
open Matrix
namespace PMix.Wedge

variable {k d : ℕ} {ι : Type*}

abbrev Chunk (ι : Type*) (d : ℕ) := {w : List ι // w.length = d}

def chunk (A : ι → Square k) (d : ℕ) (w : Chunk ι d) := multiply A w.val

theorem block_exact (A : ι → Square k) (hd : 0 < d) (w : List ι) (hw : d ∣ w.length) :
    ∃ l, multiply (chunk A d) l = multiply A w := by
  by_cases he : w.length = 0
  · rw [List.length_eq_zero_iff.mp he]; exact ⟨[],rfl⟩
  have h := Nat.le_of_dvd (Nat.pos_of_ne_zero he) hw
  have ht : (w.take d).length = d := by rw [List.length_take,min_eq_left h]
  have hr : d ∣ (w.drop d).length := by
    rw [List.length_drop]; exact Nat.dvd_sub hw dvd_rfl
  obtain ⟨l,hl⟩ := block_exact A hd (w.drop d) hr
  refine ⟨⟨w.take d,ht⟩ :: l,?_⟩
  change multiply A (w.take d) * multiply (chunk A d) l = _
  rw [hl,← multiply_append,List.take_append_drop]
termination_by w.length
decreasing_by rw [List.length_drop]; omega

theorem pad_len (m : ℕ) (hd : 0 < d) : d ∣ m + (d - m % d) := by
  refine ⟨m / d + 1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]
  have hh := Nat.mod_add_div m d
  have ht := Nat.mod_lt m hd
  omega

theorem block_pad (A : ι → Square k) (hd : 0 < d) (i : ι) (w : List ι) :
    ∃ (r : Fin (d+1)), ∃ l, multiply (chunk A d) l = multiply A w * A i ^ r.val := by
  let n := d - w.length % d
  have hl : d ∣ (w ++ List.replicate n i).length := by
    rw [List.length_append,List.length_replicate]
    exact pad_len w.length hd
  obtain ⟨l,h⟩ := block_exact A hd _ hl
  refine ⟨⟨n,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,l,?_⟩
  rw [h,multiply_append]
  simp [multiply]

theorem unit_word {A : ι → Square k} (ha : ∀ i, IsUnit (A i)) (l : List ι) :
    IsUnit (multiply A l) := by
  induction l with
  | nil => exact isUnit_one
  | cons i l ih => exact (ha i).mul ih

end PMix.Wedge
