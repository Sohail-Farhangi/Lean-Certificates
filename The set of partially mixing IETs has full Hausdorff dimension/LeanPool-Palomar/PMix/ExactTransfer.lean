module

public import PMix.ProductRecovery
public import PMix.SmallOverlaps
public import PMix.EscapeMean

/-! # The exact transfer from limiting comparisons

The same off-diagonal product assertion gives both positive partial mixing
and the sharp comparison with the alignment mass. The index of the limit
and its chart may depend on the graph; only the first product lower bound
must be uniform.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PMix

/-- One source chart, after first extraction. We need only a probability
space with compact approximation; boundaries may simply be assigned zero
mass in the chart's ambient metric space. -/
structure ExactTransfer (T : ℝ → ℝ) (ρ : CouplingSpace) (α : ℝ) where
  X : Type
  [metric : MetricSpace X]
  [ms : MeasurableSpace X]
  [borel : BorelSpace X]
  area : Measure X
  [prob : IsProbabilityMeasure area]
  [inner : area.InnerRegularCompactLTTop]
  [outer : area.OuterRegular]
  d : ℕ → X → ℝ
  coupling : PastCoupling area ρ d
  recovery : coupling.ProductRecovery α
  E : Set X
  measurable : MeasurableSet E
  cells : ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ SmallOverlaps area E d ε η
  realize : AttainsNear T (area.real E)

variable {T : ℝ → ℝ} {ρ : CouplingSpace} {α : ℝ}

namespace ExactTransfer

attribute [local instance] metric ms borel prob inner outer

theorem product_lower (D : ExactTransfer T ρ α) :
    ENNReal.ofReal α • μ.prod μ ≤ (ρ : Measure OldSquare) :=
  D.coupling.product_lower D.recovery

theorem attains (D : ExactTransfer T ρ α) : AttainsNear T (singularMass ρ) := by
  obtain ⟨ε,η,hε,hη,hcells⟩ := D.cells
  have he := (hcells.cover D.coupling.measurable).persistent hε hη
  exact D.coupling.attains_singular (D.coupling.recovers D.recovery) D.measurable he D.realize

end ExactTransfer

theorem AlignmentData.of_exact_transfer (hT : MeasurePreserving T μ μ)
    (ha : 0 < α) (hpos : ∃ a : ℝ, 0 < a ∧ AttainsNear T a)
    (h : ∀ ρ : CouplingSpace, GraphLimit T ρ → Nonempty (ExactTransfer T ρ α)) :
    AlignmentData T := by
  have hp := PM.of_graph_domination hT ha.le fun ρ hρ ↦ (h ρ hρ).some.product_lower
  exact AlignmentData.of_singular hT hp ha hpos fun ρ hρ ↦ (h ρ hρ).some.attains

end PMix
