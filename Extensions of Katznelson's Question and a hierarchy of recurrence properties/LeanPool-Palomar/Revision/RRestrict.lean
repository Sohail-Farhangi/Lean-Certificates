module
public import Revision.RTwist

/-! A cocycle in a closed subgroup almost everywhere is realized there with the exact cocycle law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

variable (H : Subgroup K) (hc : IsClosed (H : Set K))

def inside (i : ℤ) (z : Z.Y) : H :=
  if hz : z ∈ p.safe H then ⟨p.c i z,hz i⟩ else 1

include hc in
omit [IsTopologicalGroup K] [CompactSpace K] in
theorem safe_meas : MeasurableSet (p.safe H) := by
  simp only [safe,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => p.meas i hc.measurableSet

def down (hcl : IsClosed (H : Set K)) : Raw Z H where
  c := p.inside H
  meas i := by
    have h : Measurable fun z => ((p.inside H i z : H) : K) := by
      have he : (fun z => ((p.inside H i z : H) : K)) =
          (p.safe H).piecewise (p.c i) (fun _ => 1) := by
        ext1 z
        by_cases hz : z ∈ p.safe H <;> simp [inside,Set.piecewise,hz]
      rw [he]
      exact (p.meas i).piecewise (p.safe_meas H hcl) measurable_const
    exact h.subtype_mk
  add i j z := by
    apply Subtype.ext
    by_cases hz : z ∈ p.safe H
    · have ht := (p.safe_shift H z j).mpr hz
      simp [inside,hz,ht,p.add]
    · have ht := mt (p.safe_shift H z j).mp hz
      simp [inside,hz,ht]

end Raw
end Reduction

end Katznelson.Lifting
end
