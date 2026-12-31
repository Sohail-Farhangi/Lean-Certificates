module

public import PMix.ComponentNormal

/-! # Stationary ergodic decomposition with invariant parameters -/
@[expose] public section
noncomputable section
namespace PMix.Components
open PMix.Observation MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}

variable {I : Type*} {T : I → X → X}

variable {R : ℤ → X → X} (H : Frame μ T w R)
include H

variable [Countable I] [MeasurableEq Y]

theorem Frame.decompose :
    let κ := fiber μ (track μ T w R)
    ∀ᵐ x ∂μ, (∀ i, MeasurePreserving (T i) (κ x) (κ x)) ∧
      ErgodicLaw T (κ x) ∧ (∀ᵐ y ∂κ x, w y = w x) ∧
        MeasurePreserving (R 1) (κ x) (κ (R 1 x)) := by
  have : MeasurableEq (Log Y) := by
    constructor
    have h : Set.diagonal (Log Y) =
        ⋂ n : ℤ, ({p : Log Y × Log Y | (p.1 n).2 = (p.2 n).2} ∩
          ⋂ J : Finset ℕ, {p | (p.1 n).1 J = (p.2 n).1 J}) := by
      ext p
      simp only [mem_diagonal_iff,mem_iInter,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h n ↦ by rw [h]; simp,fun h ↦
        funext fun n ↦ Prod.ext (funext (h n).2) (h n).1⟩
    rw [h]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.inter
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)) ?_
    exact MeasurableSet.iInter fun J ↦ measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have he := fiber_ergodic H.vertical H.meas H.inv_track (by
    intro x y hxy J
    have h := congrFun (congrArg Prod.fst (congrFun hxy 0)) J
    simpa only [track,H.zero] using h)
  have hf := fiber_forward H.meas (H.levels 1) (shift _).measurableEmbedding H.next_track
  filter_upwards [he,hf,fiber_eq H.meas] with x hx ht hz
  refine ⟨hx.1,hx.2,?_,ht⟩
  filter_upwards [hz] with y hy
  simpa only [track,H.zero] using congrArg Prod.snd (congrFun hy 0)

end PMix.Components
