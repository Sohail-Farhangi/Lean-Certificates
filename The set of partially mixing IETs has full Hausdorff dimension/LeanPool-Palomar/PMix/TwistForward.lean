module

public import PMix.TwistTime

/-! # Shifting a finite mean into the forward half-line -/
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


open PMix.Twist.Hull

variable {f u : C.Air → ℂ}

theorem blend_plan (h : Blend C.ride C.engine u f) : ∃ v : Plan, C.planMean u v = f := by
  induction h with
  | seed =>
    refine ⟨.time 0,?_⟩
    funext p
    change C.engine 0 p * u (C.ride 0 p) = _
    rw [C.engine_zero,one_mul]
    exact congrArg u (Prod.ext rfl (by simp only [ride,Prod.map,Rat.cast_zero,C.V.together.zero]))
  | pull _ q ih =>
    obtain ⟨v,rfl⟩ := ih
    exact ⟨v.delay q,C.planMean_delay _ _ _⟩
  | half _ _ ih ig =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨w,rfl⟩ := ig
    exact ⟨.half v w,rfl⟩

theorem small_forward [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (h : C.Alone ν π)
    (a : Hull.Admissible (π.prod ν) C.ride C.engine u)
    (hu : ∀ p : C.Air, p.2.1 = p.2.2 → u p = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v : Plan, v.Forward ∧ (∫ p, ‖C.planMean u v p‖ ∂π.prod ν) < ε := by
  obtain ⟨f,hf,hl⟩ := C.alone_small h a hu he
  obtain ⟨v,hv⟩ := C.blend_plan hf
  obtain ⟨q,hq⟩ := v.schedule
  refine ⟨v.delay q,hq q le_rfl,?_⟩
  rw [C.planMean_delay,hv]
  simp only [act,norm_mul,(a.phase q).2,one_mul]
  rw [← integral_map (a.mp q).measurable.aemeasurable
    (hf.meas a).norm.aestronglyMeasurable,(a.mp q).map_eq]
  exact hl

end PMix.Sectors.Board.Rows
