module

public import PMix.CollisionTime

/-! # Only few pairs can have large integrated disagreement -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


theorem budget (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (hv : ∀ t, MeasurePreserving (T t) m m) (he : MeasurableSet E)
    {l k : ℝ} (hl : 0 < l) (hk : 0 < k) :
    k * m.real {x | k ≤ bill T E l x} ≤ m.real E * l := by
  have h : ENNReal.ofReal k * m {x | k ≤ bill T E l x} ≤
      m E * volume (Ico (0:ℝ) l) := by
    rw [← tube_mass ht hv he l,Measure.prod_apply (tube_meas ht he l),
      ← lintegral_indicator_const (measurableSet_le measurable_const (bill_meas ht he l))]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ {x | k ≤ bill T E l x}
    · rw [indicator_of_mem hx]
      exact (ENNReal.ofReal_le_ofReal (show k ≤ bill T E l x from hx)).trans
        ENNReal.ofReal_toReal_le
    rw [indicator_of_notMem hx]
    exact zero_le
  rw [Real.volume_Ico,sub_zero] at h
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le,
    ENNReal.toReal_ofReal hk.le] using ENNReal.toReal_mono (by finiteness) h

end PMix.Isolation
