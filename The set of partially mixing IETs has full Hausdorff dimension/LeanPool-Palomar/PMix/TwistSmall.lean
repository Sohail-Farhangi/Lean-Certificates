module

public import PMix.TwistAlone

/-! # Small simultaneous averages against any test vanishing on the diagonal -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


open Hull

variable {f u : C.Air → ℂ}

theorem blend_diag (h : Blend C.ride C.engine u f)
    (hu : ∀ p : C.Air, p.2.1 = p.2.2 → u p = 0) (p : C.Air) (hp : p.2.1 = p.2.2) :
    f p = 0 := by
  induction h generalizing p with
  | seed => exact hu _ hp
  | pull _ q ih =>
    rw [act,ih _ (congrArg (C.V.move q) hp),mul_zero]
  | half _ _ ih ig => simp only [ih p hp,ig p hp,zero_add,zero_div]

theorem alone_small [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (h : C.Alone ν π)
    (a : Hull.Admissible (π.prod ν) C.ride C.engine u)
    (hu : ∀ p : C.Air, p.2.1 = p.2.2 → u p = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f, Blend C.ride C.engine u f ∧ (∫ p, ‖f p‖ ∂π.prod ν) < ε := by
  obtain ⟨F,hF,hm,ht,hi⟩ := projection a
  have hc : ∀ᵐ p ∂π.prod ν, Tendsto (fun n ↦ ‖F n p‖) atTop (𝓝 0) := by
    filter_upwards [ht,h (point F) hm hi] with p hp hz
    by_cases ho : p.2.1 = p.2.2
    · apply tendsto_const_nhds.congr'
      exact .of_forall fun j ↦ by simp only [C.blend_diag (hF j) hu p ho,norm_zero]
    simpa only [hz ho,norm_zero] using hp.norm
  have hl := tendsto_integral_of_dominated_convergence (F:=fun n p ↦ ‖F n p‖)
    (f:=fun _ ↦ (0:ℝ)) (fun _ ↦ (1:ℝ)) (fun n ↦ (hF n).integrable a |>.norm.aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun p ↦ by
      rw [norm_norm]; exact (hF n).bounds a p) hc
  rw [integral_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds he)).exists
  exact ⟨F n,hF n,hn⟩

end PMix.Sectors.Board.Rows
