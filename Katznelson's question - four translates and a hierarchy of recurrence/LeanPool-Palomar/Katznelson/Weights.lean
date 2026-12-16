module
public import Katznelson.Characters

/-! The finite spectral weights and normalization. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Finset
open scoped ComplexConjugate

def weight (F : Finset ℕ) (t : Torus) : ℝ :=
  ‖∑ j ∈ F, ch j t‖ ^ 2

theorem weight_nonneg (F : Finset ℕ) (t : Torus) : 0 ≤ weight F t := sq_nonneg _

theorem weight_zero (F : Finset ℕ) : weight F 0 = (F.card:ℝ)^2 := by
  simp [weight]

theorem weight_mul (F : Finset ℕ) (n : ℤ) (t : Torus) :
    (weight F t : ℂ) * ch n t =
      ∑ i ∈ F, ∑ j ∈ F, ch ((i:ℤ)-j+n) t := by
  rw [weight,Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [ch_add,sub_eq_add_neg,ch_add,ch_neg]

theorem weight_expand (F : Finset ℕ) (q : ℕ) (n : ℤ) :
    ∑ k ∈ range q, (weight F (k • root q) : ℂ) * ch n (k • root q) =
      ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ range q, ch ((i:ℤ)-j+n) (k • root q) := by
  simp_rw [weight_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def period (m : ℕ) := 2*(m+1)

theorem total_weight {F : Finset ℕ} {m : ℕ} (hs : F ⊆ range (m+1)) :
    ∑ k ∈ range (period m), weight F (k • root (period m)) =
      (F.card:ℝ) * period m := by
  have ht := weight_expand F (period m) 0
  simp only [ch_0,mul_one,add_zero] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,ht,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have he (i : ℕ) (hi : i ∈ F) :
      ∑ j ∈ F, ∑ k ∈ range (period m), ch ((i:ℤ)-j) (k • root (period m)) = (period m:ℂ) := by
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j hj hji
      have hi' := mem_range.mp (hs hi)
      have hj' := mem_range.mp (hs hj)
      exact finite_orthogonal (by unfold period; omega) (by omega)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem zero_weight {F : Finset ℕ} {m : ℕ} (hs : F ⊆ range (m+1))
    {n : ℤ} (hn : n.natAbs ≤ m) (ha : ∀ i ∈ F, ∀ j ∈ F, (i:ℤ) + n ≠ j) :
    ∑ k ∈ range (period m), (weight F (k • root (period m)) : ℂ) *
      ch n (k • root (period m)) = 0 := by
  rw [weight_expand]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  have hi' := mem_range.mp (hs hi)
  have hj' := mem_range.mp (hs hj)
  have h := ha i hi j hj
  exact finite_orthogonal (by unfold period; omega) (by omega)

end Katznelson
end
