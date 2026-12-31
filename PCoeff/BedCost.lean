module

public import PCoeff.BedPattern

/-! # Prefix cost of a finite palette of prescriptions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}

variable {β : Type} {Q : ℕ → ℕ} (b : β) (Y : ℤ → β)


theorem cost (h : (Set.range Y).Finite) (f : Option β → ℝ) (h0 : f none = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Q D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)},
      Layout (length Q) δ C D R → ∀ n : ℕ,
        ∑ j ∈ range n, f (insertions b Y Q D R j) ≤ δ*B*n := by
  obtain ⟨M,hM⟩ := (((h.insert b).image (fun x ↦ f (some x)))).bddAbove
  let B := max 1 M
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,hB,fun {Q D C δ R} T n ↦ ?_⟩
  let X := insertions b Y Q D R
  have hb (j : ℕ) : f (X j) ≤ if forced (length Q) D R j then B else 0 := by
    by_cases hj : forced (length Q) D R j
    · rw [ite_eq_left hj]
      rcases palette_range b Y Q D R (Set.mem_range_self j) with he | ⟨y,hy,he⟩
      · change X j = none at he
        rw [he,h0]; exact hB.le
      change some y = X j at he
      rw [← he]
      exact (hM (Set.mem_image_of_mem _ hy)).trans (le_max_right _ _)
    · simp [X,insertions,atRun,hj,h0]
  refine (sum_le_sum (fun j _ ↦ hb j)).trans ?_
  rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
  have hi := T.initial n
  simp only [sites,zero_add,Nat.Ico_zero_eq_range] at hi
  rw [mul_right_comm δ B]
  exact mul_le_mul_of_nonneg_right hi hB.le

end Beds

end PMix.Fixed
