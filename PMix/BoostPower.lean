module

public import PMix.Boost
public import PMix.Admissible

/-! # From a finite expansion criterion to unbounded second growth -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} [NeZero k] {ι : Type*} {δ : ℝ} {A : ι → Square k}
    {M N : Square k}

omit [NeZero k] in
theorem size_mul_upper (hm : Nonneg M) (hn : Nonneg N) :
    size (M*N) ≤ size M * size N := by
  rw [size,size,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [row_mul]
  exact hn.upper (hm i)

theorem Admissible.size_pos (h : Admissible δ M) : 0 < size M :=
  zero_lt_one.trans_le ((h.grows 0).trans
    (single_le_sum (fun i _ ↦ h.nonneg.row i) (mem_univ 0)))

theorem Boosts.next (h : Boosts A) (ha : ∀ i, Admissible δ (A i))
    (hm : Admissible δ M) (hp : 0 < second M) :
    ∃ l, 2 * second M < second (M * multiply A l) := by
  have ht : 0 < ‖minors M‖ := (div_pos_iff_of_pos_right hm.size_pos).mp hp
  obtain ⟨i,j,a,b,he⟩ := minor_max M
  rw [← minor_flip] at he
  obtain ⟨z,hz,hf⟩ := pair_normal (abs_pos.mp (ht.trans_eq he.symm))
    (fun r t ↦ (minor_le _ _ _ _ _).trans_eq he.symm)
  obtain ⟨l,r,s,hl⟩ := h z hz
  let D := multiply A l
  have hd := Admissible.words ha l
  refine ⟨l,(lt_div_iff₀ (hm.mul hd).size_pos).mpr ?_⟩
  calc
    _ ≤ (2 * second M) * (size M * size D) :=
      mul_le_mul_of_nonneg_left (size_mul_upper hm.nonneg hd.nonneg) (by positivity)
    _ = ‖minors M‖ * (2 * size D) := by
      unfold second
      have hp' := hm.size_pos
      field_simp
    _ < ‖minors M‖ * |cross (z.1 ᵥ* D) (z.2 ᵥ* D) r s| :=
      mul_lt_mul_of_pos_left hl ht
    _ = |cross ((M*D).row i) ((M*D).row j) r s| := by
      rw [row_mul,row_mul,← test_columns (x := M.row i),swap_test,hf,he,
        swap_test z.1,test_columns]
    _ ≤ ‖minors (M*D)‖ := minor_le _ _ _ _ _

theorem second_one_pos (hk : 2 ≤ k) : 0 < second (1 : Square k) := by
  apply div_pos _ (Admissible.one k 0).size_pos
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  apply lt_of_lt_of_le _ (minor_le (1 : Square k) i j i j)
  simp [cross,h,h.symm]

theorem Boosts.high (h : Boosts A) (ha : ∀ i, Admissible δ (A i))
    (hk : 2 ≤ k) (C : ℝ) : ∃ l, C < second (multiply A l) := by
  have hp := second_one_pos hk
  have aux (n : ℕ) : ∃ l, 2^n * second (1 : Square k) ≤ second (multiply A l) := by
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact ⟨[],le_rfl⟩
    | succ n ih =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨v,hv⟩ := h.next ha (Admissible.words ha l)
        ((mul_pos (pow_pos (by norm_num) n) hp).trans_le hl)
      refine ⟨l ++ v,?_⟩
      rw [multiply_append,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left hl (by norm_num)).trans hv.le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / second (1 : Square k))
    (show (1:ℝ) < 2 by norm_num)
  obtain ⟨l,hl⟩ := aux n
  exact ⟨l,((div_lt_iff₀ hp).mp hn).trans_le hl⟩

end PMix.Wedge
