module
public import Revision.XKZMass

/-! Ergodic maximization after taking weak limits of the long segments. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence.Kriz
open Finset
open Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped BoundedContinuousFunction
variable {ε : ℝ} {A : ℕ → Stage ε}

theorem large_law (hm : Monotone (fun k => (A k).D)) :
    ∃ μ : ProbabilityMeasure (space (distSet A)), (act (distSet A)).ErgodicLaw μ ∧
      (1-ε)/2 ≤ (μ : Measure _).real (event (distSet A)) := by
  let R := distSet A
  let T := act R
  obtain ⟨μ,hi,hmax,he⟩ := Szemeredi.exists_ergodic_maximizer T.run T.cont
    (event R) (clopen_event R) T.invariant_exists
  choose x hx using segment_mass hm
  let ρ n := point (x n)
  obtain ⟨ν,_,ψ,hψ,hν⟩ := isCompact_univ.tendsto_subseq
    (x:=fun i => T.orbitLaw (ρ i) i) (fun _ => Set.mem_univ _)
  have hinv := T.weak_invariant ρ hψ.tendsto_atTop hν
  have hn := ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (read R)).tendsto ν).comp hν
  have hh : (1-ε)/2 ≤ ∫ y, read R y ∂(ν : Measure _) :=
    ge_of_tendsto' hn (fun i => hx (ψ i))
  change _ ≤ ∫ y, (event R).indicator (fun _ => (1:ℝ)) y ∂(ν : Measure _) at hh
  rw [integral_indicator (clopen_event R).isOpen.measurableSet] at hh
  simp at hh
  exact ⟨μ,⟨hi,he⟩,hh.trans (hmax ν hinv)⟩

end Katznelson.Correspondence.Kriz
end
