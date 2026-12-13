module
public import Szemeredi.GraphBoundedRows

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Classical

namespace Szemeredi.Graph

/-! # From discrepancies of individual names to squared discrepancies of tests -/
namespace CoordinateTests
variable {S Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : ProbabilityMeasure Ω} {ν : ProbabilityMeasure X}
    {u v : S → Ω → X} {q : Ultrafilter S}

def compareAt (u v : S → Ω → X) (s : S) (z : Ω) (i : Bool) : X :=
  if i then v s z else u s z

theorem compare_rectangles
    (hu : ∀ s, MeasurePreserving (u s) (μ : Measure Ω) (ν : Measure X))
    (he : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun s => (μ : Measure Ω).real {x | ¬(u s x ∈ A ↔ v s x ∈ A)})
        (q : Filter S) (𝓝 0)) :
    Rectangles μ ν (compareAt u v) (fun z _ => z) q := by
  intro A hA
  let B := (fun z _ => z) ⁻¹' box A
  have hB : MeasurableSet B := (show MeasurableSet (box A) from
    boxes_gen.meas ⟨A,hA,rfl⟩).preimage (Measurable.of_eval fun _ => measurable_id)
  have hb := he _ (hA true)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with s hs
  let C := compareAt u v s ⁻¹' box A
  let W := {z | ¬(u s z ∈ A true ↔ v s z ∈ A true)}
  have hm (z) (hz : z ∉ W) : z ∈ C ↔ z ∈ u s ⁻¹' B := by
    apply forall_congr'
    intro i
    cases i
    · rfl
    · exact (not_not.mp hz).symm
  have h₁ : C ⊆ u s ⁻¹' B ∪ W := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inr hw
    · exact Or.inl ((hm z hw).mp hz)
  have h₂ : u s ⁻¹' B ⊆ C ∪ W := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inr hw
    · exact Or.inl ((hm z hw).mpr hz)
  have ht := (measureReal_mono (μ := (μ : Measure Ω)) h₁).trans (measureReal_union_le _ _)
  have hl := (measureReal_mono (μ := (μ : Measure Ω)) h₂).trans (measureReal_union_le _ _)
  rw [(hu s).measureReal_preimage hB.nullMeasurableSet] at ht hl
  change (μ : Measure Ω).real W < ε at hs
  change dist ((μ : Measure Ω).real C) ((ν : Measure X).real B) < ε
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem compare_squared
    (hu : ∀ s, MeasurePreserving (u s) (μ : Measure Ω) (ν : Measure X))
    (hv : ∀ s, MeasurePreserving (v s) (μ : Measure Ω) (ν : Measure X))
    (he : ∀ A : Set X, MeasurableSet A →
      Tendsto (fun s => (μ : Measure Ω).real {x | ¬(u s x ∈ A ↔ v s x ∈ A)})
        (q : Filter S) (𝓝 0))
    {f : X → 𝕜} (hf : Measurable f) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    Tendsto (fun s => ∫ z, ‖f (u s z) - f (v s z)‖ ^ 2 ∂(μ : Measure Ω))
      (q : Filter S) (𝓝 0) := by
  have hm (s : S) (i : Bool) :
      MeasurePreserving (fun z => compareAt u v s z i) (μ : Measure Ω) (ν : Measure X) := by
    cases i
    · exact hu s
    · exact hv s
  have ht := bounded (ρ := fun _ => ν) hm (Measurable.of_eval fun _ => measurable_id)
    (compare_rectangles hu he) (f := fun _ => f) (fun _ => hf) (fun _ => hb)
    (F := fun x => ‖x false - x true‖ ^ 2) (by fun_prop)
  simpa [compareAt] using ht

end CoordinateTests

end Szemeredi.Graph
