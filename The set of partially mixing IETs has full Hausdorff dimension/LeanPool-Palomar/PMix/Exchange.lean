module

public import PMix.Dynamics
public import Mathlib.GroupTheory.Perm.Basic

/-! Half-open exchanges in left-to-right coordinates. A permutation gives the final
rank of each original label. Values outside the original interval play no role. -/
@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace PMix

variable {k : ℕ}

def Normalized (x : Fin k → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∑ i, x i = 1

def cut (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j with π j < π i, x j

def src (x : Fin k → ℝ) (i : Fin k) : Set ℝ :=
  Ico (cut 1 x i) (cut 1 x i + x i)

def dst (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (i : Fin k) : Set ℝ :=
  Ico (cut π x i) (cut π x i + x i)

def offset (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  cut π x i - cut 1 x i

def exchange (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ i, (src x i).indicator (fun y ↦ y + offset π x i) t

/-- Literal discontinuity at every positive source cut. These cuts are interior
for normalized lengths, so the arbitrary extension outside [0,1) is irrelevant. -/
def Genuine (π : Equiv.Perm (Fin k)) (x : Fin k → ℝ) : Prop :=
  ∀ i, 0 < cut 1 x i → ¬ ContinuousAt (exchange π x) (cut 1 x i)

end PMix
