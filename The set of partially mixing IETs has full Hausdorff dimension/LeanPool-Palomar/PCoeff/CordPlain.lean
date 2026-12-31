module

public import PCoeff.CordShallow

/-! # Signed paths constrained to a single row -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

namespace Cord
variable {g h m n : Fin k} {D E W A₁ A₂ : List (Fin k)}
variable {d₀ d₁ : Fin k → Fin k → Prop}

open Defect.Riding Defect.Riding.Ports


inductive Plain (W : List (Fin k)) (z : Fin k → ℝ) (P : ℝ → Prop) :
    Fin k → ℝ → List (Fin k) → Fin k → Prop
  | stop (i : Fin k) (a : ℝ) : Plain W z P i a [] i
  | step {i j o : Fin k} {a : ℝ} {U : List (Fin k)} :
      P (a-z i) → After W i o → Plain W z P o (a-z i) U j →
      Plain W z P i a (i::U) j

variable {P : ℝ → Prop}

theorem Plain.first (h : Plain W z P i a U j) (he : i ≠ j) : P (a-z i) := by
  cases h with
  | stop => contradiction
  | step h _ _ => exact h

theorem Plain.inside (h : Plain W z P i a U j)
    (hl : vector (prior i W) m < vector (prior j W) m) (hne : m ≠ i) :
    P (position W z i + a - position W z m) := by
  induction h with
  | stop => exact (lt_irrefl _ hl).elim
  | @step i j o a U hv ha _ ih =>
    by_cases h : m = o
    · rw [h,ha z]
      simpa using hv
    have hr := step_row ha
    rw [← show vector (prior o W) m = vector (prior i W) m by
        rw [hr,Pi.add_apply,point,Pi.single_eq_of_ne hne,add_zero]] at hl
    have hh := ih hl h
    rwa [ha z,add_assoc,add_sub_cancel] at hh

end Cord

end Strand

end Hinge

end Prism
end PMix.Fixed
