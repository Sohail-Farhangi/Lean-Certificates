module

public import PCoeff.LineBase

/-! # Local integral bilinear certificates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℤ

def Pair (n : ℕ) (x y : Fin k → ℝ) (t : ℝ) :=
  ∃ A : Mat k, (∀ i j, |(A i j:ℝ)| ≤ n) ∧ t = y ⬝ᵥ ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x)

theorem Bound.real (h : Bound n a) (i : Fin k) : |(a i:ℝ)| ≤ n := by
  exact_mod_cast h i

theorem outer (ha : Bound m a) (hb : Bound n b) (x y : Fin k → ℝ) :
    Pair (m*n) x y (eval a y * eval b x) := by
  let A : Mat k := Matrix.of (fun i j ↦ a i*b j)
  refine ⟨A,fun i j ↦ ?_,?_⟩
  · simp only [A,of_apply,Int.cast_mul,abs_mul,Nat.cast_mul]
    exact mul_le_mul (ha.real _) (hb.real _) (abs_nonneg _) (Nat.cast_nonneg _)
  simp only [eval,A,mulVec,dotProduct,Matrix.map_apply,of_apply,Int.cast_mul,sum_mul,mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

theorem Pair.add (h : Pair m x y s) (g : Pair n x y t) : Pair (m+n) x y (s+t) := by
  obtain ⟨A,ha,rfl⟩ := h
  obtain ⟨B,hb,rfl⟩ := g
  refine ⟨A+B,fun i j ↦ ?_,?_⟩
  · rw [Matrix.add_apply,Int.cast_add,Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (ha i j) (hb i j))
  have he : (A+B).map (Int.cast : ℤ → ℝ) = A.map Int.cast + B.map Int.cast := by
    ext; simp
  rw [he,add_mulVec,dotProduct_add]

end Pencil

end PMix.Fixed
