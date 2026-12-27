module
public import Revision.MHeight
public import Revision.MSupport

/-! The same witness has exact measurable height: neither an isomorphism nor a component presentation can lower it. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting MeasureTheory
variable {n : ℕ} {g : Motion (X n)} {d : Base} {R : Set ℕ}

def MeasuredSharp (n : ℕ) (g : Motion (X n)) :=
  ∃ (ν : ProbabilityMeasure (X n)) (he : (Run g).ErgodicLaw ν),
    Height (n+1) (measured he.1) ∧ ¬ ByComponents (RankAtMost n) (measured he.1)

theorem measured_sharp (h : Tri g d) (hs : Revised.Strict g.home)
    (hp : ∀ Y, ByComponents (RankAtMost n) Y → AdmissibleReturns R Y)
    (hm : ¬ (Run g).Recurrent R) : MeasuredSharp n g := by
  have hi := hs.2
  simp_rw [← Paper.invariant_iff] at hi
  obtain ⟨ν,he⟩ := (Run g).ergodic_exists
  exact ⟨ν,he,triangular_height h hi he,fun hh =>
    hm (open_of_returns ((Paper.minimal_iff _).mpr hs.1) (hp _ hh))⟩

end Katznelson.Stack
end
