module

public import Szemeredi.Symbols

/-! # Joint actions and their cumulative return correlations -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

/-- A probability-preserving action of the direct product of k copies of G.
Restricting to the factors gives k cross-commuting actions. -/
structure PSystem (k : ℕ) (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  T : (Fin k → G) → X → X
  one : ∀ x, T 1 x = x
  mul : ∀ a b x, T (a * b) x = T a (T b x)
  mp : ∀ a, MeasurePreserving (T a) μ μ

attribute [instance] PSystem.prob

namespace PSystem

variable {k : ℕ} {G : Type*} [Group G] {X : Type*} [MeasurableSpace X]
  (P : PSystem k G X)

def corner (A : Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A}

def corr (A : Set X) (g : G) : ℝ := P.μ.real (P.corner A g)

theorem measurableSet_corner {A : Set X} (hA : MeasurableSet A) (g : G) :
    MeasurableSet (P.corner A g) := by
  rw [corner, ofPred_forall]
  exact MeasurableSet.iInter fun j => (P.mp (prefixMap j g)).measurable hA

@[simp] theorem corner_one (A : Set X) : P.corner A 1 = A := by
  have e (j : Fin (k + 1)) : prefixMap j (1 : G) = 1 := by
    ext
    simp [prefixMap]
  ext x
  simp [corner, e, P.one]

@[simp] theorem corr_one (A : Set X) : P.corr A 1 = P.μ.real A := by
  simp only [corr, corner_one]

end PSystem
end Szemeredi
