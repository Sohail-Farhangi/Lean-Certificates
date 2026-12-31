module

public import PMix.GroupedWords

/-! # Obtaining the contraction constant from the fixed terminal factor -/
@[expose] public section
noncomputable section
open Finset Matrix PMix.SectionMap
open scoped Matrix
namespace PMix.Tree.Branches

variable {I : Type*} {k : ℕ} {S : Branches I (Fin k → ℝ)}
    {A : I → Matrix (Fin k) (Fin k) ℝ} {δ : ℝ}

theorem exists_row_ratio (M : Matrix (Fin k) (Fin k) ℝ) (hp : ∀ i j, 0 < M i j) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ i j t, c * M i t ≤ M i j := by
  let U := (univ : Finset (Fin k × Fin k × Fin k)).image
    (fun p ↦ M p.1 p.2.1 / M p.1 p.2.2)
  let V := insert ((1:ℝ)/2) U
  have hv : V.Nonempty := ⟨_, mem_insert_self _ _⟩
  have hmin := min'_mem V hv
  have hl : V.min' hv ≤ 1/2 := min'_le V _ (mem_insert_self _ _)
  refine ⟨V.min' hv, ?_, by linarith, ?_⟩
  · rcases mem_insert.mp hmin with h|h
    · rw [h]; norm_num
    · obtain ⟨p, _, he⟩ := mem_image.mp h
      rw [← he]
      exact div_pos (hp _ _) (hp _ _)
  · intro i j t
    exact (le_div_iff₀ (hp i t)).mp (min'_le V _ (mem_insert_of_mem
      (mem_image.mpr ⟨(i,j,t),mem_univ _,rfl⟩)))

theorem rows_of_right_factor (M : Matrix (Fin k) (Fin k) ℝ) (hp : ∀ i j, 0 < M i j)
    (B : I → Matrix (Fin k) (Fin k) ℝ) (hb : ∀ a i j, 0 ≤ B a i j)
    (hA : ∀ a, A a = B a * M)
    (hcol : ∀ a j, 0 < ∑ i, A a i j)
    (hδ : 0 < δ) (hs : S.base ⊆ simplex k)
    (hi : ∀ x ∈ S.base, ∀ j, δ ≤ x j)
    (hf : ∀ a, S.branch a = project (A a)) :
    ∃ c : ℝ, S.UniformRows A c δ := by
  obtain ⟨c,hc,hc₁,hr⟩ := exists_row_ratio M hp
  refine ⟨c,hc,hc₁,hδ,hs,hi,hf,?_,hcol,?_⟩
  · intro a i j
    rw [hA,Matrix.mul_apply]
    exact sum_nonneg fun p _ ↦ mul_nonneg (hb a i p) (hp _ _).le
  · intro a i j t
    rw [hA,Matrix.mul_apply,Matrix.mul_apply,mul_sum]
    apply sum_le_sum
    intro p _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr p j t) (hb a i p)

end PMix.Tree.Branches
