module

public import IET.BoundaryCount
public import IET.BoundaryPrefix

/-!
# The cone of differences of two starts
The same constant bounds the gains of all pairs in all words. Consequently a bounded
height interval contains only finitely many possible forward indices even when the
height has a nontrivial kernel. The convolution with a strip array is genuinely finite.
-/

@[expose] public section

noncomputable section

namespace IET.Prefix

variable {ι κ : Type*}

/-- A single coordinate constant exists for every positive finite alphabet. -/
theorem cone_constant [Fintype ι] [Fintype κ] (g : ι → κ → ℤ) (r : (κ → ℤ) →+ ℝ)
    (hg : ∀ a, 0 < r (g a)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a i, |(g a i : ℝ)| ≤ C * r (g a) := by
  let c := fun a i ↦ |(g a i : ℝ)| / r (g a)
  have hc (a : ι) (i : κ) : 0 ≤ c a i := div_nonneg (abs_nonneg _) (hg a).le
  refine ⟨∑ a, ∑ i, c a i, ?_, ?_⟩
  · exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ hc a i
  intro a i
  apply (div_le_iff₀ (hg a)).mp
  calc
    _ ≤ ∑ j, c a j := Finset.single_le_sum (fun j _ ↦ hc a j) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum
      (fun b _ ↦ Finset.sum_nonneg fun j _ ↦ hc b j) (Finset.mem_univ a)

theorem start_cone (g : ι → κ → ℤ) (r : (κ → ℤ) →+ ℝ) (C : ℝ)
    (hg : ∀ a i, |(g a i : ℝ)| ≤ C * r (g a)) (w : List ι) (b : κ → ℤ) :
    ∀ x ∈ starts g w b, ∀ i, |(x.2 i : ℝ) - b i| ≤ C * (r x.2 - r b) := by
  induction w generalizing b with
  | nil => simp [starts]
  | cons a w ih =>
    intro x hx i
    rcases List.mem_cons.mp hx with he|ht
    · subst x
      simp
    have hi := ih (b + g a) x ht i
    rw [Pi.add_apply, Int.cast_add, map_add] at hi
    obtain ⟨hl,hu⟩ := abs_le.mp hi
    obtain ⟨gl,gu⟩ := abs_le.mp (hg a i)
    apply abs_le.mpr
    constructor <;> linarith

theorem pair_cone (g : ι → κ → ℤ) (r : (κ → ℤ) →+ ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ a i, |(g a i : ℝ)| ≤ C * r (g a)) (w : List ι) (b : κ → ℤ) :
    ∀ x ∈ starts g w b, ∀ y ∈ starts g w b, ∀ i,
      |((y.2 - x.2) i : ℝ)| ≤ C * |r (y.2 - x.2)| := by
  induction w generalizing b with
  | nil => simp [starts]
  | cons a w ih =>
    intro x hx y hy i
    rcases List.mem_cons.mp hx with he|ht
    · subst x
      rw [Pi.sub_apply, Int.cast_sub, map_sub]
      exact (start_cone g r C hg _ _ y hy i).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
    rcases List.mem_cons.mp hy with he|hu
    · subst y
      rw [Pi.sub_apply, Int.cast_sub, map_sub, abs_sub_comm, abs_sub_comm (r _)]
      exact (start_cone g r C hg (a::w) b x (List.mem_cons.mpr (.inr ht)) i).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) hC)
    exact ih _ x ht y hu i

end IET.Prefix

namespace IET.Boundary

open Finset

variable {κ Γ M : Type*} [Fintype κ] [AddCommGroup Γ] [Zero M]

/-- Every height-truncation of a forward array in the cone has finite support. -/
theorem finite_in_slab (π : (κ → ℤ) →+ Γ) (r : Γ →+ ℝ) (K : (κ → ℤ) → M)
    (C : ℝ) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|) (R : ℝ) :
    Set.Finite {v | K v ≠ 0 ∧ |r (π v)| ≤ R} := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (C * R)
  apply (box κ n).finite_toSet.subset
  intro v hv
  apply (mem_box v n).mpr
  exact fun i ↦ ((hcone v hv.1 i).trans (mul_le_mul_of_nonneg_left hv.2 hC)).trans hn.le

/-- No infinite cancellation or summation convention is needed when pairing
the forward array with a backward array in a strip. -/
theorem finite_overlap {N : Type*} [Zero N] (π : (κ → ℤ) →+ Γ) (r : Γ →+ ℝ)
    (K : (κ → ℤ) → M) (j : Γ → N)
    (C H : ℝ) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (hj : ∀ t, j t ≠ 0 → |r t| ≤ H) (u : Γ) :
    Set.Finite {v | K v ≠ 0 ∧ j (u - π v) ≠ 0} := by
  apply (finite_in_slab π r K C hC hcone (|r u|+H)).subset
  intro v hv
  refine ⟨hv.1, ?_⟩
  have hh := hj _ hv.2
  rw [map_sub] at hh
  have h := abs_le.mp hh
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (r u), neg_le_abs (r u)]

end IET.Boundary

end
