module

public import PMix.Exchange
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Theorem A of *The set of partially mixing IETs has full Hausdorff dimension*.
We take the maximum over permutations, not the minimum. Neither a measurable
choice of the coefficient nor a common rigidity sequence for different maps
is imposed. The switch g = true requires genuine discontinuities. -/

@[expose] public section
noncomputable section

open Set
open scoped ENNReal

namespace PMix

abbrev Property := (ℝ → ℝ) → Prop

def hasPM : Property := fun T ↦
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ PM T α

def simultaneous : Property := fun T ↦
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ PM T α ∧ PR T (1 - α)

def lengths {k : ℕ} (π : Equiv.Perm (Fin k)) (g : Bool) (P : Property) :
    Set (Fin k → ℝ) :=
  {x | Normalized x ∧ (g = true → Genuine π x) ∧ P (exchange π x)}

def dimension (k : ℕ) (g : Bool) (P : Property) : ℝ≥0∞ :=
  ⨆ π : Equiv.Perm (Fin k),
    dimH ((EuclideanSpace.equiv (Fin k) ℝ).symm '' lengths π g P)

/-- Both assertions of Theorem A, with and without the genuine-cuts requirement. -/
def TheoremA : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ g : Bool,
    dimension k g simultaneous = ((k - 1 : ℕ) : ℝ≥0∞) ∧
    dimension k g hasPM = ((k - 1 : ℕ) : ℝ≥0∞)

end PMix
