module

public import PMix.SecondLower
public import PMix.Admissible

/-! # Uniform escape of maximal minors for long words -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {J M N : Square k} {ι : Type*} {A : ι → Square k}

theorem size_mul_lower (h : Nonneg M) (hg : ∀ i, 2 ≤ total (N.row i)) :
    size M * 2 ≤ size (M*N) := by
  rw [size,size,sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [row_mul,total_vec,total,sum_mul]
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg j) (h i j)

theorem size_words [NeZero k] (hA : ∀ i, Admissible δ (A i))
    (hg : ∀ i j, 2 ≤ total ((A i).row j)) (l : List ι) :
    1 + (l.length : ℝ) ≤ size (multiply A l) := by
  induction l using List.reverseRecOn with
  | nil =>
    change 1 + (([] : List ι).length : ℝ) ≤ size (1 : Square k)
    rw [← size_eq,vecMul_one,total_one,List.length_nil,Nat.cast_zero,add_zero]
    exact_mod_cast (show 1 ≤ k from NeZero.pos k)
  | append_singleton l i ih =>
    have hh := size_mul_lower (Admissible.words hA l).nonneg (hg i)
    rw [multiply_append,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    rw [show multiply A [i] = A i by simp [multiply]]
    linarith only [ih,hh,Nat.cast_nonneg (α := ℝ) l.length]

theorem minors_words [NeZero k] (hJ : Jᵀ = -J) (hu : IsUnit J) (ht : Transverse J)
    (hδ : 0 < δ) (hd : δ * k ≤ 1) (hA : ∀ i, Admissible δ (A i))
    (hs : ∀ i, Preserves J (A i)) (hg : ∀ i j, 2 ≤ total ((A i).row j)) (C : ℝ) :
    ∃ n : ℕ, ∀ l : List ι, l.length = n → C < ‖minors (multiply A l)‖ := by
  obtain ⟨c,hc,h⟩ := transverse_size hJ hu ht hδ hd
  obtain ⟨n,hn⟩ := exists_nat_gt (C/c)
  refine ⟨n,?_⟩
  rintro l rfl
  have hv := (Admissible.words hA l).controlled (Preserves.words hs l) hd
  have hl := (le_div_iff₀ hv.pos).mp (h _ hv)
  rw [div_lt_iff₀ hc,mul_comm (l.length : ℝ)] at hn
  exact hn.trans_le ((mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left zero_le_one).trans (size_words hA hg l)) hc.le).trans hl)

end PMix.Wedge
