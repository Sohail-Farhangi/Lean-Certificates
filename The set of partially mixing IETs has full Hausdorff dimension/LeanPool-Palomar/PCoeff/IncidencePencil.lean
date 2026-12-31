module

public import PCoeff.IncidenceTail
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # The two-parameter pencil and continuity of its mass -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


def pencil (P G H : Kernel k) (s t : ℝ) : Kernel k :=
  P - s • G - t • H

theorem pencil_eval (P G H : Kernel k) (s t : ℝ) (x y : Space k) :
    pencil P G H s t x y = P x y - s * G x y - t * H x y := by simp [pencil]

theorem pencil_cont (P G H : Kernel k) :
    Continuous (fun z : ℝ × ℝ ↦ pencil P G H z.1 z.2) := by
  unfold pencil
  have h₁ : Continuous (fun z : ℝ × ℝ ↦ z.1 • G) := continuous_fst.smul continuous_const
  have h₂ : Continuous (fun z : ℝ × ℝ ↦ z.2 • H) := continuous_snd.smul continuous_const
  let : NormedAddCommGroup (Kernel k) := inferInstance
  exact (continuous_const.sub h₁).sub h₂

theorem mass_cont (μ ν : Measure (Space k)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hr : 0 < r) : Continuous (fun B : Kernel k ↦ mass μ ν B r) := by
  refine continuous_iff_continuousAt.mpr fun B ↦ ?_
  apply continuousAt_of_dominated (F := fun A : Kernel k ↦ sample A r) (μ := μ.prod ν)
    (bound := fun _ ↦ 1/r)
  · exact Eventually.of_forall fun _ ↦ (sample_cont _ _).aestronglyMeasurable
  · refine Eventually.of_forall fun A ↦ Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs,sample,abs_of_nonneg (tent_nn _ _)]
    exact tent_bound hr _
  · exact integrable_const _
  refine Eventually.of_forall fun z ↦ Continuous.continuousAt ?_
  exact (continuous_tent _).comp
    ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)

end Incidence

end PMix.Fixed
