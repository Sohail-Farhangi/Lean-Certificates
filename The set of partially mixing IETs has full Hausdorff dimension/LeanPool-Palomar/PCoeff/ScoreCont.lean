module

public import PCoeff.ScoreLeg

/-! # Continuity of itinerary endpoints and lengths -/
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


def mass (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) (x : Fin k → ℝ) :=
  max (stop r i w x - start r i w x) 0

theorem strip_mass (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) (x : Fin k → ℝ) :
    volume.real (strip r i w x) = mass r i w x := by
  rw [strip,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal']
  rfl

theorem pos_cont (u : List (Fin k)) (j : Fin k) :
    Continuous (fun x : Fin k → ℝ ↦ position u x j) :=
  (readFlag u j).continuous_of_finiteDimensional

theorem lo_hi (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) :
    Continuous (lo r i w) ∧ Continuous (hi r i w) := by
  induction w with
  | nil =>
    exact ⟨pos_cont _ _,(pos_cont _ _).add (continuous_apply i)⟩
  | cons j w ih =>
    have hj : Continuous (fun x ↦ r.jump x j) :=
      (pos_cont r.bottom j).sub (pos_cont r.top j)
    exact ⟨(pos_cont _ _).max (ih.1.sub hj),
      ((pos_cont _ _).add (continuous_apply j)).min (ih.2.sub hj)⟩

theorem mass_cont (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) :
    Continuous (mass r i w) :=
  ((((pos_cont r.top i).add (continuous_apply i)).min (lo_hi r i w).2).sub
    ((pos_cont r.top i).max (lo_hi r i w).1)).max continuous_const

end Score

end Clock

end PMix.Fixed
