module
public import Szemeredi.GraphInduction
public import Szemeredi.ArrayRealization

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Reduction of the two mixed theorems to one identity-row extension -/
namespace Suffix
attribute [local instance] Ultrafilter.semigroup
universe u v

def ExtendRows (k : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    ∀ p : Ultrafilter Gamma, p*p = p → Insertion μ p

variable {k : ℕ}

theorem ExtendRows.realizable (h : ExtendRows k) : Seeds.Realizable k :=
  fun μ hi p hp => seed_of_insertion hi (h μ hi p hp) (fun hh => hh.realization)

theorem ExtendRows.recurrence (h : ExtendRows k) : IdempotentRecurrence k :=
  h.realizable.idempotent

theorem ExtendRows.mixed (h : ExtendRows k) (δ : ℝ) (hδ : 0 < δ) :
    UniformMixed.{u,v} k δ :=
  mixed_of_idempotent h.recurrence δ hδ

theorem ExtendRows.corners (h : ExtendRows k) (δ : ℝ) (hδ : 0 < δ) :
    UniformCorners.{u} k δ :=
  corners_of_mixed (h.mixed δ hδ)

theorem zero_axes : ExtendRows 0 := by
  intro μ _ p _ d a hd hk
  omega

end Suffix
end Szemeredi.Graph
