module
public import Katznelson.Defs

/-! At most one signed carry at a place, over all integer starting points. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

/-- Split off a radix after an arbitrary signed step. The quotient identity
allows the same calculation to be iterated up the word. -/
theorem digit_step (z a b q : ℤ) (hq : 0 < q) (ha : |a| ≤ q) :
    let w := z % q
    let w' := (z + (a + q*b)) % q
    ∃ k : ℤ, (-1 ≤ k ∧ k ≤ 1) ∧ w' = w + a - q*k ∧
      (z + (a + q*b))/q = z/q + b + k := by
  let k := (z%q+a) / q
  have h₀ := Int.emod_nonneg z hq.ne'
  have h₁ := Int.emod_lt_of_pos z hq
  obtain ⟨ha₀,ha₁⟩ := abs_le.mp ha
  have hk : -1 ≤ k ∧ k ≤ 1 := by
    constructor
    · unfold k
      rw [Int.le_ediv_iff_mul_le hq]
      simp only [neg_one_mul]
      omega
    · have : k < 2 := (Int.ediv_lt_iff_lt_mul hq).mpr (by omega)
      omega
  have he : z + (a + q*b) = z%q + a + q*(z/q+b) := by
    rw [mul_add]
    have h := Int.emod_add_mul_ediv z q
    omega
  refine ⟨k,hk,?_,?_⟩
  · rw [he,Int.add_mul_emod_self_left]
    exact eq_sub_iff_add_eq.mpr (Int.emod_add_mul_ediv _ _)
  rw [he,Int.add_mul_ediv_left _ _ hq.ne']
  exact add_comm _ _

end Katznelson.FourCopies
end
