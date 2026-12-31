module

public import PCoeff.ShapeOrder

/-! # A basis position records whether a label precedes another -/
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


theorem rank0 (hn : A.Nodup) (hx : ∀ j, 0 ≤ x j)
    (hi : i ∈ A) (hj : j ∈ A) :
    position A (Pi.single i 1) j = 0 ∨
      position A (Pi.single i 1) j = 1 ∧ position A x i + x i ≤ position A x j := by
  induction A with
  | nil => contradiction
  | cons o A ih =>
    have ho := (List.nodup_cons.mp hn).1
    by_cases h : j = o
    · subst j; exact Or.inl (by simp [position])
    have hj' := (List.mem_cons.mp hj).resolve_left h
    simp only [position,h,ite_false]
    by_cases h' : i = o
    · subst i
      right
      rw [pos_other A ho,ite_eq_left rfl,Pi.single_eq_same,add_zero,zero_add]
      exact ⟨rfl,le_add_of_nonneg_right (pos0 A hx j)⟩
    rw [Pi.single_eq_of_ne (Ne.symm h'),zero_add,ite_eq_right h',add_assoc]
    simpa only [add_le_add_iff_left] using
      ih (List.nodup_cons.mp hn).2 ((List.mem_cons.mp hi).resolve_left h') hj'

end Shape

end Prism
end PMix.Fixed
