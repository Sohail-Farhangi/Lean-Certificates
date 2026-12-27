module
public import Revision.XUMix
public import Revision.Failure

/-! The zero entropy witness with both equivalent mathematical descriptions of weak mixing on one probability measure. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

open Dynamics Paper Revised

def StrictObstruction (S : Set ℕ) := ∃ (X : Set Ω) (_ : IsClosed X) (_ : X.Nonempty)
    (F : X ≃ₜ X) (μ : ProbabilityMeasure X) (U : Set X),
    Strict F ∧ Rigid F ∧ WeakMix F (μ : Measure X) ∧
    Ergodic (Prod.map F F) ((μ : Measure X).prod (μ : Measure X)) ∧
    coverEntropy F Set.univ = 0 ∧ IsOpen U ∧ U.Nonempty ∧ missed F S U

theorem obstruction {X : Set Ω} (C : Record X) : StrictObstruction C.S := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  have : Nonempty X := C.nonempty.to_subtype
  obtain ⟨μ,hμ⟩ := C.T.ergodic_exists
  obtain ⟨U,ho,hn,hm⟩ := C.misses
  exact ⟨X,C.closed,C.nonempty,C.T.homeo 1,μ,U,strict_of_system _ C.minimal C.unique,
    C.rigidity,C.weak hμ.1,square C hμ,zero_of_rigid (C.T.cont 1) C.rigidity,ho,hn,hm⟩


end Katznelson.ZeroCase.Sections
end
