module
public import Revision.XUClosure
public import Revision.XUTotal

/-! Return to a single event in measure simultaneously with uniform convergence to the generator. -/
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

theorem reach {μ : ProbabilityMeasure X} (h : C.T.InvariantLaw μ) (A : Space μ)
    (hb : TotallyBounded (Set.range (fun n => lift h n A))) :
    ∃ n : ℕ → ℕ, Tendsto (fun i => front (go C.T 1 ^ n i)) atTop (𝓝 (front (go C.T 1))) ∧
      Tendsto (fun i => (μ:Measure X) ((C.T (n i) ⁻¹' (A : Set X)) ∆ (A : Set X))) atTop (𝓝 0) := by
  have hc : IsCompact (orbit (lift h) A) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hb.closure,isClosed_closure.isComplete⟩
  have := isCompact_iff_compactSpace.mp hc
  let y : orbit (lift h) A := ⟨A,subset_closure ⟨0,(lift h).zero _⟩⟩
  have hg : go C.T 1 ∈ C.G := subset_closure ⟨1,zpow_one _⟩
  obtain ⟨n,_,hn,he⟩ := C.proposition20_2 _ hg _
    (orbit_distal (lift h) A (fun j => (iso h j).completion_map)) y
  refine ⟨n,((Motion.emb (Y:=X)).continuous.fst.tendsto _).comp hn,?_⟩
  have ht : Tendsto (fun i => lift h (n i) A) atTop (𝓝 (↑A : Completion (Space μ))) :=
    (continuous_subtype_val.tendsto _).comp he
  have hw := ht.edist (tendsto_const_nhds (x:=(↑A : Completion (Space μ))))
  rw [edist_self] at hw
  simp only [lift_map,Completion.edist_eq,MeasuredSets.edist_def] at hw
  exact hw


end Katznelson.ZeroCase.Sections
end
