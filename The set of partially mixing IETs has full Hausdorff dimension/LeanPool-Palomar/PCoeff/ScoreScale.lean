module

public import PCoeff.ScoreCont

/-! # Itinerary lengths are positively homogeneous -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

namespace Score
variable {D : Finset (List (Fin k))}


theorem leg_smul (ht : 0 < t) (r : Rows (Fin k)) (i : Fin k)
    (w : List (Fin k)) (x : Fin k → ℝ) :
    lo r i w (t • x) = t * lo r i w x ∧ hi r i w (t • x) = t * hi r i w x := by
  induction w with
  | nil => simp [lo,hi,position_smul,mul_add]
  | cons j w ih =>
    simp only [lo,hi,ih.1,ih.2,Rows.jump,position_smul,Pi.smul_apply,smul_eq_mul,
      mul_max_of_nonneg _ _ ht.le,mul_min_of_nonneg _ _ ht.le,mul_sub,mul_add,and_self]

theorem mass_smul (ht : 0 < t) (r : Rows (Fin k)) (i : Fin k)
    (w : List (Fin k)) (x : Fin k → ℝ) :
    mass r i w (t • x) = t * mass r i w x := by
  obtain ⟨hl,hh⟩ := leg_smul ht r i w x
  simp only [mass,start,stop,hl,hh,position_smul,Pi.smul_apply,smul_eq_mul,
    mul_max_of_nonneg _ _ ht.le,mul_min_of_nonneg _ _ ht.le,mul_sub,mul_add,mul_zero]

end Score

end Clock

end PMix.Fixed
