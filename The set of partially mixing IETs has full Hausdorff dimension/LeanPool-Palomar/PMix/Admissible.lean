module

public import PMix.FlagDrift

/-! # A semigroup of nonnegative matrices acting on height directions -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {x y : Row k} {M N J : Square k}

structure Admissible (δ : ℝ) (M : Square k) : Prop where
  nonneg : Nonneg M
  grows : ∀ i, 1 ≤ total (M.row i)
  unit : IsUnit M
  inside : ∀ x, (∀ i, 0 ≤ x i) → Spread x δ → Spread (x ᵥ* M) δ

theorem total_single (i : Fin k) : total (Pi.single i 1 : Row k) = 1 := by
  simp [total,Pi.single_apply]

theorem Admissible.one (k : ℕ) (δ : ℝ) : Admissible δ (1 : Square k) where
  nonneg i j := by simp only [Matrix.one_apply]; split <;> norm_num
  grows i := by simp [total,Matrix.one_apply]
  unit := isUnit_one
  inside x _ h := by simpa using h

theorem Admissible.inc (h : Admissible δ M) (hx : ∀ i, 0 ≤ x i) :
    total x ≤ total (x ᵥ* M) := by
  rw [total_vec]
  exact sum_le_sum fun i _ ↦ le_mul_of_one_le_right (hx i) (h.grows i)

theorem row_mul (M N : Square k) (i : Fin k) : (M*N).row i = M.row i ᵥ* N := by
  funext j
  simp only [Matrix.row_apply,Matrix.mul_apply,Matrix.vecMul,dotProduct]

theorem Admissible.mul (h : Admissible δ M) (g : Admissible δ N) :
    Admissible δ (M*N) where
  nonneg i j := by
    rw [Matrix.mul_apply]
    exact sum_nonneg fun a _ ↦ mul_nonneg (h.nonneg i a) (g.nonneg a j)
  grows i := by
    rw [row_mul]
    exact (h.grows i).trans (g.inc (h.nonneg i))
  unit := h.unit.mul g.unit
  inside x hx hs := by
    rw [← vecMul_vecMul]
    exact g.inside _ (h.nonneg.vec hx) (h.inside _ hx hs)

theorem Admissible.words {ι : Type*} {A : ι → Square k}
    (h : ∀ i, Admissible δ (A i)) (l : List ι) : Admissible δ (multiply A l) := by
  induction l with
  | nil => exact Admissible.one _ _
  | cons i l ih => exact (h i).mul ih

theorem Preserves.words {ι : Type*} {A : ι → Square k}
    (h : ∀ i, Preserves J (A i)) (l : List ι) : Preserves J (multiply A l) := by
  induction l with
  | nil => simp [Preserves,multiply]
  | cons i l ih => exact (h i).mul ih

theorem total_one (k : ℕ) : total (1 : Row k) = k := by simp [total]

theorem Admissible.controlled [NeZero k] (h : Admissible δ M)
    (hs : Preserves J M) (hd : δ * k ≤ 1) : Controlled J δ M := by
  refine ⟨h.nonneg,?_,hs,h.inside _ (fun _ ↦ zero_le_one) (fun _ ↦ ?_)⟩
  · rw [← size_eq]
    refine le_trans ?_ (h.inc (fun _ ↦ zero_le_one))
    rw [total_one]
    exact_mod_cast (show 1 ≤ k from NeZero.pos k)
  · rw [total_one]
    exact hd

theorem Admissible.of_ratio (h : Nonneg M) (hg : ∀ i, 1 ≤ total (M.row i))
    (hu : IsUnit M) (hr : ∀ i j t, (δ*k) * M i t ≤ M i j) : Admissible δ M := by
  refine ⟨h,hg,hu,?_⟩
  intro x hx _ j
  have ha (a : Fin k) : δ * k * (x ᵥ* M) a ≤ (x ᵥ* M) j := by
    simp only [vecMul,dotProduct,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr i j a) (hx i)
  have he := sum_le_sum (s := univ) fun i _ ↦ ha i
  simp only [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have hk : 0 < (k:ℝ) := by exact_mod_cast Fin.pos j
  apply le_of_mul_le_mul_left _ hk
  unfold total
  linarith only [he]

end PMix.Wedge
