module

public import PMix.LatticeWalk
public import PMix.AffineLine

/-! # Uniform growth and inverse bounds on finite dictionaries -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge Finset
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k}
  {δ B C : ℝ} {M N : Square k} {h : Row k}

structure Stretch (B : ℝ) (M : Square k) : Prop where
  one : 1 ≤ B
  upper : ∀ x, ‖x ᵥ* M‖ ≤ B * ‖x‖
  lower : ∀ x, ‖x‖ ≤ B * ‖x ᵥ* M‖
  grows : ∀ x, (∀ i, 0 ≤ x i) → total (x ᵥ* M) ≤ B * total x

theorem Stretch.pos (h : Stretch B M) : 0 < B := zero_lt_one.trans_le h.one

theorem Stretch.mul (hm : Stretch B M) (hn : Stretch C N) (ha : Nonneg M) :
    Stretch (B*C) (M*N) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hm.one hn.one,?_,?_,?_⟩
  · intro x
    rw [← vecMul_vecMul,mul_comm B C,mul_assoc]
    exact (hn.upper _).trans (mul_le_mul_of_nonneg_left (hm.upper _) hn.pos.le)
  · intro x
    rw [← vecMul_vecMul,mul_assoc]
    exact (hm.lower _).trans (mul_le_mul_of_nonneg_left (hn.lower _) hm.pos.le)
  · intro x hx
    rw [← vecMul_vecMul,mul_comm B C,mul_assoc]
    exact (hn.grows _ (ha.vec hx)).trans (mul_le_mul_of_nonneg_left (hm.grows _ hx) hn.pos.le)

theorem Stretch.words (ha : ∀ i, Admissible δ (A i)) (hb : ∀ i, Stretch B (A i))
    (w : List ι) : Stretch (B^w.length) (multiply A w) := by
  induction w with
  | nil =>
    change Stretch (B^0) (1 : Square k)
    constructor <;> simp
  | cons i w ih =>
    rw [List.length_cons,pow_succ']
    exact (hb i).mul ih (ha i).nonneg

theorem stretch_exists [Fintype ι] (ha : ∀ i, Admissible δ (A i)) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ i, Stretch B (A i) := by
  let c (i : ι) := max (size (A i)) (max (k * bound (A i)) (k * bound (A i)⁻¹))
  have hc (i) : 0 ≤ c i := (ha i).nonneg.size_ge.trans (le_max_left _ _)
  let B := 2 + ∑ i, c i
  have hp : 2 ≤ B := le_add_of_nonneg_right (sum_nonneg (fun i _ ↦ hc i))
  refine ⟨B,hp,?_⟩
  intro i
  have hi : c i ≤ B := (single_le_sum (fun j _ ↦ hc j) (mem_univ i)).trans
    (le_add_of_nonneg_left (by norm_num))
  obtain ⟨hs,hl⟩ := max_le_iff.mp hi
  obtain ⟨hu,hv⟩ := max_le_iff.mp hl
  refine ⟨(by linarith only [hp]),?_,?_,?_⟩
  · intro x
    apply (vec_norm _ _).trans
    rw [mul_comm ‖x‖,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  · intro x
    have hh := vec_norm (A i)⁻¹ (x ᵥ* A i)
    rw [undo_vec _ (ha i).unit,mul_comm ‖x ᵥ* A i‖,← mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  · intro x hx
    rw [mul_comm B]
    exact ((ha i).nonneg.upper hx).trans (mul_le_mul_of_nonneg_left hs
      (sum_nonneg fun j _ ↦ hx j))

end PMix.Window
