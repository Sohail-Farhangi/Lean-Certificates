module

public import PMix.SeparatedPair
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Measurability of the suffix tests -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower MeasureTheory
open scoped Classical
namespace PMix.Cascade

variable {k : ℕ}

theorem measurable_fault (H : ℕ → Row k) (η : ℝ) (i : ℕ) :
    MeasurableSet {x : ℝ | fault H η x i} := by
  have he : {x : ℝ | fault H η x i} =
      ⋂ a : Fin k → ℤ, {x : ℝ | η < ‖integerRow a - x • H i‖} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter,fault,away]
    constructor
    · intro h a
      exact h _ ⟨a,rfl⟩
    rintro h z ⟨a,rfl⟩
    exact h a
  rw [he]
  exact MeasurableSet.iInter fun a ↦ (isOpen_lt continuous_const
    (show Continuous (fun x : ℝ ↦ ‖integerRow a - x • H i‖) by fun_prop)).measurableSet

theorem measurable_weight (H : ℕ → Row k) (η : ℝ) (s m : ℕ) :
    Measurable (fun t : ℝ ↦ weight (fault H η t) s m) := by
  have he : (fun t : ℝ ↦ weight (fault H η t) s m) =
      fun t ↦ ∑ i ∈ Finset.Ico s m,
        Set.indicator {x : ℝ | fault H η x i} (fun _ ↦ (1 : ℝ)) t := by
    funext t
    simp [weight,violations,Set.indicator]
  rw [he]
  exact Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (measurable_fault H η i)

theorem measurable_slice {X : Type*} [MeasurableSpace X] {x y : X → ℝ}
    (hx : Measurable x) (hy : Measurable y) (H : ℕ → Row k) (η ρ : ℝ) (N m : ℕ) :
    MeasurableSet {z : X | Slice H η ρ N m (x z) (y z)} :=
  (measurableSet_le ((measurable_weight H (η/2) (N-m) N).comp (hx.sub hy))
    measurable_const).inter (measurableSet_le measurable_const
    ((measurable_weight H (η/2/2) (N-m) (N-m/2)).comp hx))

end PMix.Cascade
