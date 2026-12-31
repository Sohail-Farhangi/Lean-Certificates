module

public import PCoeff.BankTail

/-! # Exact and strict cases of the narrow-tail length -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem tail_below (hx : ∀ j, 0 < x j) (D : ℝ) (A : List (Fin k)) :
    tail D x A ≤ spanLen A x ∧ (spanLen A x = tail D x A ↔ thin D x A) := by
  induction A using List.reverseRecOn with
  | nil => simp [tail,spanLen,thin]
  | append_singleton A i ih =>
    rw [spanLen_append,thin_last,show spanLen [i] x = x i by simp [spanLen]]
    rcases le_or_gt (x i) D with h|h
    · rw [tail_add h,add_comm (x i),add_left_inj]
      exact ⟨add_le_add ih.1 le_rfl,by simp [ih.2,h]⟩
    rw [tail_zero h]
    have hh := add_pos_of_nonneg_of_pos (spanLen_nonneg A hx) (hx i)
    exact ⟨hh.le,by simp [hh.ne',not_le.mpr h]⟩

theorem tail_stop (h : ¬thin D x B) (A : List (Fin k)) :
    tail D x (A ++ B) = tail D x B := by
  induction B using List.reverseRecOn with
  | nil => simp [thin] at h
  | append_singleton B i ih =>
    rw [← List.append_assoc]
    rcases le_or_gt (x i) D with hi|hi
    · rw [tail_add hi,tail_add hi,ih (fun hh ↦ h (thin_last.mpr ⟨hh,hi⟩))]
    rw [tail_zero hi,tail_zero hi]

theorem tail_after (hw : D < x w) (A B : List (Fin k)) :
    tail D x (A ++ w::B) = tail D x B := by
  induction B using List.reverseRecOn with
  | nil => simpa [tail,spanLen] using tail_zero hw A
  | append_singleton B i ih =>
    rw [← List.cons_append,← List.append_assoc]
    rcases le_or_gt (x i) D with hi|hi
    · rw [tail_add hi,tail_add hi,ih]
    rw [tail_zero hi,tail_zero hi]

theorem tail_congr (he : ∀ j ∈ A, x j = y j) : tail D x A = tail D y A := by
  induction A using List.reverseRecOn with
  | nil => simp [tail,spanLen]
  | append_singleton A i ih =>
    have hh := he i (by simp)
    rcases le_or_gt (x i) D with hi|hi
    · rw [tail_add hi,tail_add (hh ▸ hi : y i ≤ D),hh,
        ih (fun j hj ↦ he j (List.mem_append_left _ hj))]
    rw [tail_zero hi,tail_zero (hh ▸ hi : D < y i)]

end Bank

end Traverse
end PMix.Fixed
