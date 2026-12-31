module

public import PCoeff.ShapeOrder

/-! # The support endpoint is detected by a single step function -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Shape
variable {s c : ℝ} {V U : List (Fin k)} {v : Fin k → ℝ}


theorem end_step (hn : A.Nodup) (hx : ∀ j, 0 ≤ x j) (hi : i ∈ A)
    (hp : 0 < x i) (he : position A x i + x i = spanLen A x)
    (hj : j ∈ A) :
    position A (Pi.single i 1) j = if position A x j = spanLen A x then 1 else 0 := by
  induction A with
  | nil => contradiction
  | cons o A ih =>
    have h₁ := (List.nodup_cons.mp hn).1
    have h₂ := (List.nodup_cons.mp hn).2
    have hs : spanLen (o::A) x = x o + spanLen A x := by simp [spanLen]
    by_cases h : j = o
    · subst j
      have hpos : 0 < spanLen (o::A) x := he ▸ add_pos_of_nonneg_of_pos (pos0 _ hx _) hp
      simp [position,hpos.ne]
    have hj' := (List.mem_cons.mp hj).resolve_left h
    rw [position,ite_eq_right h,position,ite_eq_right h,hs]
    simp only [add_right_inj]
    by_cases h' : i = o
    · subst i
      rw [position,ite_eq_left rfl,zero_add,hs] at he
      have hz : position A x j = spanLen A x := by
        linarith only [he,tip0 hj' hx,pos0 A hx j,hx j]
      simp [pos_other A h₁,hz]
    rw [position,ite_eq_right h',hs,add_assoc,add_right_inj] at he
    rw [Pi.single_eq_of_ne (Ne.symm h'),zero_add,ih h₂ ((List.mem_cons.mp hi).resolve_left h') he hj']

end Shape

end Prism
end PMix.Fixed
