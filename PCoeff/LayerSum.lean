module

public import PCoeff.Regenerate

/-! # Summing over possible stopping lengths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Radial
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Law ι} {L : ℝ}


variable {n : ℕ}

theorem Law.comm_fin (P : Law ι) (f : Fin n → ι → ℝ) :
    P.avg (fun i ↦ ∑ k, f k i) = ∑ k, P.avg (f k) := by
  simp only [avg,Finset.mul_sum]
  exact Finset.sum_comm

theorem Law.union (P : Law ι) (F : ι → ι → ℝ) (D : Fin n → ι → ι → ℝ)
    (hn : ∀ k i j, 0 ≤ D k i j)
    (hsub : ∀ i j, F i j ≠ 0 → ∃ k, F i j ≤ D k i j)
    (h : ∀ k, P.avg (fun i ↦ P.avg (D k i)) ≤ L) :
    P.avg (fun i ↦ P.avg (F i)) ≤ n * L := by
  have h₁ : ∀ i j, F i j ≤ ∑ k, D k i j := by
    intro i j
    by_cases he : F i j = 0
    · rw [he]
      exact Finset.sum_nonneg fun k _ ↦ hn k i j
    obtain ⟨k,hk⟩ := hsub i j he
    exact hk.trans (Finset.single_le_sum (f := fun k ↦ D k i j)
      (fun k _ ↦ hn k i j) (Finset.mem_univ k))
  refine (P.mono fun i ↦ P.mono (h₁ i)).trans ?_
  simp_rw [P.comm_fin (fun k j ↦ D k _ j)]
  rw [P.comm_fin (fun k i ↦ P.avg fun j ↦ D k i j)]
  exact (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ h k).trans_eq (by simp)

end Radial

end PMix.Fixed
