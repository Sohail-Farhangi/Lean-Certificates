module
public import Revision.XUFixed
public import Revision.XUProduct

/-! The weakly mixing witness: product ergodicity, in particular for the Cartesian square, alongside the eigenvalue formulation. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

variable {X : Set Ω} (C : Record X)

/-- The same law is weakly mixing in the product formulation. -/
theorem product {μ : ProbabilityMeasure X} (h : C.T.ErgodicLaw μ)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    {S : System Y} {ν : ProbabilityMeasure Y} (hs : S.ErgodicLaw ν) :
    Ergodic (Prod.map (S 1) (C.T 1)) ((ν:Measure Y).prod (μ:Measure X)) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  refine Ergodic.of_preimage_eq ((hs.1 1).prod (h.1 1)) ?_
  intro A ha he
  apply zero_one hs h.1 ha he
  filter_upwards [section_orbit h.1 hs.1 ha he] with y hy
  exact h.generator.aeconst_set (sectionAt μ ha y).2.nullMeasurableSet
    (fixed C h.1 _ hy)

theorem square {μ : ProbabilityMeasure X} (h : C.T.ErgodicLaw μ) :
    Ergodic (Prod.map (C.T 1) (C.T 1)) ((μ:Measure X).prod (μ:Measure X)) :=
  product C h h

end Katznelson.ZeroCase.Sections
end
