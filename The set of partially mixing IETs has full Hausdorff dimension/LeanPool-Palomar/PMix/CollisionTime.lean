module

public import PMix.CollisionCell

/-! # Integrated disagreement on a finite vertical segment -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}

def tube (T : ℝ → X → X) (E : Set X) (l : ℝ) :=
  {q : X × ℝ | q.2 ∈ Ico 0 l ∧ T q.2 q.1 ∈ E}

def bill (T : ℝ → X → X) (E : Set X) (l : ℝ) (p : X) :=
  volume.real (Prod.mk p ⁻¹' tube T E l)

theorem tube_meas (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (he : MeasurableSet E) (l : ℝ) : MeasurableSet (tube T E l) :=
  (measurableSet_Ico.preimage measurable_snd).inter (he.preimage ht)

theorem bill_meas (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (he : MeasurableSet E) (l : ℝ) : Measurable (bill T E l) :=
  (measurable_measure_prodMk_left (tube_meas ht he l)).ennreal_toReal

theorem tube_mass (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (hv : ∀ t, MeasurePreserving (T t) m m) (he : MeasurableSet E) (l : ℝ) :
    m.prod volume (tube T E l) = m E * volume (Ico (0:ℝ) l) := by
  rw [Measure.prod_apply_symm (tube_meas ht he l),← lintegral_indicator_const measurableSet_Ico]
  refine lintegral_congr fun t ↦ ?_
  by_cases h : t ∈ Ico (0:ℝ) l
  · rw [indicator_of_mem h]
    simpa only [tube,preimage,mem_ofPred_eq,h,true_and] using (hv t).measure_preimage he.nullMeasurableSet
  rw [indicator_of_notMem h]
  simp only [tube,preimage,mem_ofPred_eq,h,false_and,ofPred_false,measure_empty]

end PMix.Isolation
