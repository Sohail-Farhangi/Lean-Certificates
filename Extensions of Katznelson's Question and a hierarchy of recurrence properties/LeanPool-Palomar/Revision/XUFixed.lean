module
public import Revision.XUNear
public import Revision.XUSmall

/-! Every set with totally bounded orbit is already invariant modulo the unique invariant law. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

open Hull Motion
variable {X : Set Ω} (C : Record X)

theorem fixed {μ : ProbabilityMeasure X} (h : C.T.InvariantLaw μ) (A : Space μ)
    (hb : TotallyBounded (Set.range (fun n => lift h n A))) :
    C.T 1 ⁻¹' (A : Set X) =ᵐ[(μ:Measure X)] (A : Set X) := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp C.closed.isCompact
  obtain ⟨n,hn,ht⟩ := reach C h A hb
  simp only [go_pow] at hn
  have hm (i) : MeasurePreserving (front (go C.T (n i))) (μ:Measure X) μ := h _
  have l : (μ:Measure X) (C.T 1 ⁻¹' (A : Set X) \ (A : Set X)) = 0 :=
    small hn hm A.2 ht
  have h' : Tendsto (fun i => (μ:Measure X)
      ((C.T (n i) ⁻¹' (A : Set X)ᶜ) ∆ (A : Set X)ᶜ)) atTop (𝓝 0) := by
    simpa only [Set.preimage_compl,compl_symmDiff_compl] using ht
  have r : (μ:Measure X) (C.T 1 ⁻¹' (A : Set X)ᶜ \ (A : Set X)ᶜ) = 0 :=
    small hn hm A.2.compl h'
  rw [Set.preimage_compl,compl_sdiff_compl] at r
  exact measure_symmDiff_eq_zero_iff.mp (measure_union_null l r)


end Katznelson.ZeroCase.Sections
end
