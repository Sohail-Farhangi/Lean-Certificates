module

public import PCoeff.EdgeSandwich
public import PCoeff.Skew

/-! # Radical invariance of the displacement and elapsed roof time -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem orthogonal (hp : p.Valid) (hx : height p x = 0) (z : Fin k → ℝ) :
    height p z ⬝ᵥ x = 0 := by
  have he : form p *ᵥ x = 0 := by
    rw [← vecMul_transpose,skew hp,vecMul_neg,applied,hx,neg_zero]
  rw [← applied,← dotProduct_mulVec,he,dotProduct_zero]

theorem roof_eq (hp : p.Valid) (h : height p (x - v) = 0) (z : Fin k → ℝ) :
    height p z ⬝ᵥ x = height p z ⬝ᵥ v := by
  rw [← sub_eq_zero,← dotProduct_sub]
  exact orthogonal hp h z

theorem jump_eq (hp : p.Valid) (h : height p (x - v) = 0) (z : Fin k → ℝ) :
    p.jump z ⬝ᵥ x = p.jump z ⬝ᵥ v := by
  simpa [height_jump] using roof_eq hp h z

theorem endpoint (hp : p.Valid) (hx : ∀ i, 0 < x i) (h : follows p x w a b) :
    b = a + p.jump x ⬝ᵥ vector w := by
  induction w generalizing a with
  | nil =>
    have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,visits]
    rw [he,dotProduct_zero,add_zero]
    exact Eq.symm h
  | cons i w ih =>
    rw [follows] at h
    have he : p.jump x ⬝ᵥ vector [i] = p.jump x i := by simp [vector,dotProduct,visits]
    rw [ih h.2,hp.iet_apply hx h.1,cons_vector i w,dotProduct_add,he,add_assoc]
    rfl

theorem diff (s t : ℝ) : last s t = first s t + s := by
  unfold first last
  rcases le_total 0 s with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

end Edge

end PMix.Fixed
