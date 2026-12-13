module

public import Mathlib.Combinatorics.Hindman
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Szemeredi

abbrev Gamma := FreeGroup ℕ

abbrev ShiftSpace (k : ℕ) := (Fin k → Gamma) → Bool

instance gammaCountable : Countable Gamma := inferInstanceAs (Countable (Quot _))

def symShift {k : ℕ} (g : Fin k → Gamma) (x : ShiftSpace k) : ShiftSpace k :=
  fun t => x (t * g)

def prefixMap {G : Type*} [Monoid G] {k : ℕ} (j : Fin (k + 1)) (g : G) : Fin k → G :=
  fun i => if i.val < j.val then g else 1

def mainEvent (k : ℕ) : Set (ShiftSpace k) := {x | x 1 = true}

def cornerEvent (k : ℕ) (g : Gamma) : Set (ShiftSpace k) :=
  {x | ∀ j : Fin (k+1), x (prefixMap j g) = true}

def ShiftInvariant {k : ℕ} (μ : ProbabilityMeasure (ShiftSpace k)) : Prop :=
  ∀ a : Fin k → Gamma, MeasurePreserving (symShift a) (μ : Measure _) μ

attribute [local instance] Ultrafilter.mul

/-- The specialization of Proposition 3.1 used for the compactness reduction. -/
def IdempotentRecurrence (k : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    0 < (μ : Measure _).real (mainEvent k) →
    ∀ p : Ultrafilter Gamma, p * p = p →
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun g => (μ : Measure _).real (cornerEvent k g)) p (𝓝 c)

theorem continuous_symShift {k : ℕ} (a : Fin k → Gamma) : Continuous (symShift a) :=
  continuous_pi fun t => continuous_apply (t * a)

theorem isClopen_mainEvent (k : ℕ) : IsClopen (mainEvent k) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 1)

theorem isClopen_cornerEvent (k : ℕ) (g : Gamma) : IsClopen (cornerEvent k g) := by
  rw [cornerEvent, ofPred_forall]
  exact isClopen_iInter_of_finite fun j =>
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (prefixMap j g))

end Szemeredi
