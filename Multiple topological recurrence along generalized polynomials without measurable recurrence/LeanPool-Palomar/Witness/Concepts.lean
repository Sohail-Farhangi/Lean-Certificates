module
public import Witness.InverseLimit
public import Witness.Kronecker
public import Witness.Halves
public import Mathlib.Analysis.Analytic.Basic

/-! Concrete tests used to state the two distal clauses.
These definitions are independent of the selection of return times. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory
variable {X Y : Type*}

structure Sheets (J : X → X) (π : X → Y) : Prop where
  onto : Function.Surjective π
  free : ∀ x, J x ≠ x
  fibers : ∀ x y, π x = π y ↔ x = y ∨ x = J y

variable [MeasurableSpace X] [MeasurableSpace Y]

def PurePoint (T : Dyn X) : Prop :=
  (Submodule.span ℂ {f | ∃ z : ℂ, T.koopmanRep step f = z • f}).topologicalClosure = ⊤

section
variable [TopologicalSpace Y] [AddCommGroup Y]

/-- Rank two in the explicit compact skew-product presentation. -/
structure RankTwo (T : Dyn (X × Y)) (R : Dyn X) (ν : Measure Y) : Prop where
  ergodic : Ergodic (T.act step) T.measure
  base_ergodic : Ergodic (R.act step) R.measure
  base_spectrum : DiscreteSpectrum R
  compact : CompactSpace Y
  metrizable : TopologicalSpace.MetrizableSpace Y
  group : IsTopologicalAddGroup Y
  borel : BorelSpace Y
  normalized : IsProbabilityMeasure ν
  invariant : ν.IsAddLeftInvariant
  product : T.measure = R.measure.prod ν
  extension : ∃ c : X → Y, Measurable c ∧ ∀ p, T.act step p = (R.act step p.1,c p.1 + p.2)
  not_rank_one : ¬ PurePoint T

end

namespace Torus

variable [TopologicalSpace X]

def AllOrbits (T : Dyn X) := ∀ x, DenseRange fun g => T.act g x

def Distal (T : Dyn Square) : Prop :=
  ∀ p q : Square, p ≠ q → ∃ r : ℝ, 0 < r ∧ ∀ n : ZZ, r ≤ dist (T.act n p) (T.act n q)

abbrev Cover := ℝ × ℝ
def project (p : Cover) : Square := (wrap p.1,wrap p.2)

def AnalyticLift (f : Square → Square) : Prop :=
  ∃ F : Cover → Cover, (∀ x, AnalyticAt ℝ F x) ∧ ∀ x, project (F x) = f (project x)

def AnalyticDiffeomorphism (T : Dyn Square) : Prop :=
  (∃ R : Square ≃ₜ Square, ⇑R = T.act step ∧ ⇑R.symm = T.act step⁻¹) ∧
  AnalyticLift (T.act step) ∧ AnalyticLift (T.act step⁻¹)

end Torus
end Witness
