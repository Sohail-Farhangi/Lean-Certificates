module

public import PMix.ComponentDisintegrate
public import PMix.ComponentAdvance

/-! # Two-sided observation of invariant tests -/
@[expose] public section
noncomputable section
namespace PMix.Components
open PMix.Observation MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}

variable {I : Type*} {T : I → X → X}


def shift (Y : Type*) [MeasurableSpace Y] : (ℤ → Y) ≃ᵐ (ℤ → Y) where
  toFun y k := y (k+1)
  invFun y k := y (k-1)
  left_inv y := funext fun k ↦ congrArg y (sub_add_cancel k 1)
  right_inv y := funext fun k ↦ congrArg y (by omega : k + 1 - 1 = k)
  measurable_toFun := Measurable.of_eval fun k ↦ measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun k ↦ measurable_pi_apply _

abbrev Log (Y : Type*) := ℤ → (Finset ℕ → ℝ) × Y

def track (μ : Measure X) (T : I → X → X) (w : X → Y) (R : ℤ → X → X)
    (x : X) : Log Y :=
  fun n ↦ (fun J ↦ signal μ T (test X J) (R n x),w (R n x))

structure Frame (μ : Measure X) (T : I → X → X) (w : X → Y) (R : ℤ → X → X) : Prop where
  vertical : ∀ i, MeasurePreserving (T i) μ μ
  levels : ∀ n, MeasurePreserving (R n) μ μ
  zero : ∀ x, R 0 x = x
  next : ∀ n, R n ∘ R 1 =ᵐ[μ] R (n+1)
  normal : ∀ n i, ∃ j, R n ∘ T i =ᵐ[μ] T j ∘ R n
  base : Measurable w
  invariant : ∀ i, w ∘ T i =ᵐ[μ] w

variable {R : ℤ → X → X} (H : Frame μ T w R)
include H

omit [IsProbabilityMeasure μ] [Nonempty X] in
theorem Frame.meas : Measurable (track μ T w R) := by
  apply Measurable.of_eval
  intro n
  refine Measurable.prodMk (Measurable.of_eval fun J ↦ ?_) (H.base.comp (H.levels n).measurable)
  exact (measurable_signal μ (fun i ↦ (H.vertical i).measurable) (test_meas J)).comp
    (H.levels n).measurable

end PMix.Components
