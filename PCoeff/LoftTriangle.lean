module

public import PCoeff.LoftIdentity

/-! # An integral triangular part of the height pairing -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open PMix.Window PMix.Fixed.Absolute.Frame Matrix
variable {w : Fin k} {A : Matrix (Fin k) (Fin k) ℝ}


structure Split (p : Rows (Fin k)) (A : Matrix (Fin k) (Fin k) ℝ) : Prop where
  diff : A - Aᵀ = form p
  diag : ∀ i, A i i = 0
  whole : ∀ i j, Whole (A i j)

def tri (p : Rows (Fin k)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i < j then form p i j else 0

theorem tri_split (hp : p.Valid) : Split p (tri p) := by
  refine ⟨?_,fun i ↦ by simp [tri],?_⟩
  · ext i j
    have he : form p j i = -form p i j := congrFun (congrFun (skew hp) i) j
    simp only [tri,Matrix.sub_apply,transpose_apply,of_apply]
    rcases lt_trichotomy i j with ht|rfl|ht
    · rw [ite_eq_left ht,ite_eq_right ht.not_gt,sub_zero]
    · simp only [lt_self_iff_false,↓reduceIte]; linarith only [he]
    rw [ite_eq_right ht.not_gt,ite_eq_left ht,he]
    ring
  intro i j
  simp only [tri,of_apply]
  split
  · rw [basis_form]
    obtain ⟨a,h⟩ := grid_height p (vector_grid [i])
    rw [Traverse.Region.vector_one] at h
    exact ⟨a j,congrFun h j⟩
  exact ⟨0,by simp⟩

def B (A : Matrix (Fin k) (Fin k) ℝ) (x y : Fin k → ℝ) := (x ᵥ* A) ⬝ᵥ y

theorem whole_coord (h : Grid x) (i : Fin k) : Whole (x i) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a i,rfl⟩

theorem Split.whole_B {y : Fin k → ℝ} (h : Split p A) (hx : Grid x) (hy : Grid y) : Whole (B A x y) := by
  refine whole_sum _ fun j ↦ Whole.mul ?_ (whole_coord hy j)
  exact whole_sum _ fun i ↦ (whole_coord hx i).mul (h.whole i j)

end Loft
end Relay
end RankBand
end PMix.Fixed
