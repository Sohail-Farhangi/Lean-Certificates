module

public import PMix.OrbitDrift

/-! # Level-set representation of absolute differences -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


def crossBelow (f : X → ℝ) (t : ℝ) := boundary {x | f x ≤ t}

theorem cross_meas {f : X → ℝ} (hf : Measurable f) :
    MeasurableSet {p : (X × X) × ℝ | p.1 ∈ crossBelow f p.2} := by
  have he : {p : (X × X) × ℝ | p.1 ∈ crossBelow f p.2} =
      {p : (X × X) × ℝ | f p.1.1 ≤ p.2} \ {p | f p.1.2 ≤ p.2} ∪
      {p | f p.1.2 ≤ p.2} \ {p | f p.1.1 ≤ p.2} := by
    ext p
    simp only [crossBelow,boundary,mem_ofPred_eq,mem_union,Set.mem_sdiff]
    tauto
  rw [he]
  have h₁ : MeasurableSet {p : (X × X) × ℝ | f p.1.1 ≤ p.2} := measurableSet_le (hf.comp measurable_fst.fst) measurable_snd
  have h₂ : MeasurableSet {p : (X × X) × ℝ | f p.1.2 ≤ p.2} := measurableSet_le (hf.comp measurable_fst.snd) measurable_snd
  exact (h₁.diff h₂).union (h₂.diff h₁)

def axis := volume.restrict (Ico (-1:ℝ) 1)

instance : IsFiniteMeasure axis := by unfold axis; infer_instance

theorem axis_size : axis.real univ = 2 := by
  unfold axis
  rw [measureReal_restrict_apply_univ,Real.volume_real_Ico]
  norm_num

omit [MeasurableSpace X] in
theorem cross_area {f : X → ℝ} (hb : ∀ x, |f x| ≤ 1) (p : X × X) :
    axis.real {t | p ∈ crossBelow f t} = |f p.1 - f p.2| := by
  have hh : {t | p ∈ crossBelow f t} = Ico (min (f p.1) (f p.2)) (max (f p.1) (f p.2)) := by
    ext t
    simp only [crossBelow,boundary,mem_ofPred_eq,mem_Ico,min_le_iff,max_le_iff,
      ← not_le]
    tauto
  have hsub : Ico (min (f p.1) (f p.2)) (max (f p.1) (f p.2)) ⊆ Ico (-1:ℝ) 1 :=
    Ico_subset_Ico (le_min (abs_le.mp (hb _)).1 (abs_le.mp (hb _)).1)
      (max_le (abs_le.mp (hb _)).2 (abs_le.mp (hb _)).2)
  rw [hh,axis,measureReal_def,Measure.restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left hsub,
    ← measureReal_def,Real.volume_real_Ico_of_le min_le_max]
  rw [max_sub_min_eq_abs,abs_sub_comm]

end PMix.Twist
