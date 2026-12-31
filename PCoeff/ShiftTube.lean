module

public import PMix.NearBound

/-! # A finite union of shifted diagonal tubes -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shift
open Finset
variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {α : ℝ} {A B : Set ℝ} {N : ℕ}


def target (T : ℝ → ℝ) (N : ℕ) (A : Set ℝ) :=
  ⋃ j ∈ range N, T^[j] ⁻¹' A

def tube (T : ℝ → ℝ) (N n : ℕ) (r : ℝ) :=
  ⋃ j ∈ range N, nearSet T (n+j) r

theorem tube_meas (hT : Measurable T) (N n : ℕ) (r : ℝ) :
    MeasurableSet (tube T N n r) :=
  (range N).measurableSet_biUnion fun _ _ ↦ nearSet_measurable hT _ _

theorem target_meas (hT : Measurable T) (N : ℕ) (hA : MeasurableSet A) :
    MeasurableSet (target T N A) :=
  (range N).measurableSet_biUnion fun j _ ↦ hA.preimage (hT.iterate j)

theorem target_bound (hT : MeasurePreserving T μ μ) (N : ℕ) (hA : MeasurableSet A) :
    μ.real (target T N A) ≤ N * μ.real A := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  simp only [fun j ↦ (hT.iterate j).measureReal_preimage hA.nullMeasurableSet,
    sum_const,card_range,nsmul_eq_mul,le_refl]

end Shift

end PMix.Fixed
