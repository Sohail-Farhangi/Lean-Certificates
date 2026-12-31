module

public import PCoeff.LinePath
public import PCoeff.LineMax

/-! # Linear complexity bounds for a path of prescribed length -/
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


def price (p : Rows (Fin k)) (m : ℕ) := fee p * (m+1)

theorem fee_le (p : Rows (Fin k)) (m : ℕ) : fee p ≤ price p m :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem leg_bound (p : Rows (Fin k)) (w : List (Fin k)) :
    Line (price p w.length) (lower p w) ∧ Line (price p w.length) (upper p w) := by
  induction w with
  | nil =>
    simp only [List.length_nil,price,fee,Nat.zero_add,mul_one]
    exact ⟨(zero_line k).mono (Nat.zero_le _),(line_span p.top).mono (by omega)⟩
  | cons i w ih =>
    rw [List.length_cons,show price p (w.length+1) = price p w.length + fee p from Nat.mul_succ _ _]
    exact ⟨((line_pos p.top i).mono (by unfold fee; omega)).max (ih.1.sub (line_jump p i)),
      (((line_pos p.top i).add (coord i)).mono (by unfold fee; omega)).min (ih.2.sub (line_jump p i))⟩

def offset (p : Rows (Fin k)) (w : List (Fin k)) (x : Fin k → ℝ) :=
  p.jump x ⬝ᵥ vector w

theorem offset_bound (p : Rows (Fin k)) (w : List (Fin k)) :
    Line (price p w.length) (offset p w) := by
  induction w with
  | nil =>
    have he : offset p [] = (fun _ ↦ 0) := by ext; simp [offset,dotProduct,vector,visits]
    rw [he]
    exact (zero_line _).mono (Nat.zero_le _)
  | cons i w ih =>
    have he : offset p (i::w) = fun x ↦ offset p w x + p.jump x i := by
      funext x
      rw [offset,cons_vector i w,dotProduct_add,add_comm]
      simp [offset,dotProduct,vector,visits]
    rw [he,List.length_cons,show price p (w.length+1) = price p w.length + fee p from Nat.mul_succ _ _]
    exact ih.add (line_jump p i)

end Pencil

end PMix.Fixed
