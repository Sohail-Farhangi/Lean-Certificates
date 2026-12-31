module

public import PMix.Apart

/-! # Separating almost all frequency pairs for a continuous measure -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter Real
open scoped Topology
namespace PMix.Cascade

variable {ν : Measure ℝ} [IsFiniteMeasure ν] [NullSingletonClass ν]

theorem ae_pairs (hν : ∀ᵐ x ∂ν, x ∈ Set.Ico 0 1) :
    ∀ᵐ z ∂ν.prod ν, |z.1-z.2| ∈ Set.Ioo (0:ℝ) 1 := by
  refine (Measure.ae_prod_iff_ae_ae ((show Continuous (fun z : ℝ × ℝ ↦ |z.1-z.2|) by fun_prop).measurable
    measurableSet_Ioo)).mpr ?_
  filter_upwards [hν] with x hx
  have h : ∀ᵐ y ∂ν, y ≠ x := by
    refine ae_iff.mpr ?_
    simp
  filter_upwards [hν,h] with y hy hne
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne)),
    abs_lt.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩⟩

theorem few_near (hν : ∀ᵐ x ∂ν, x ∈ Set.Ico 0 1) {b : ℝ} (hb : 0 < b) :
    ∃ ε > 0, (ν.prod ν).real {z | z.1-z.2 ∉ apart ε} < b := by
  let e := fun n : ℕ ↦ 1/((n:ℝ)+1)
  let U := fun n ↦ {z : ℝ × ℝ | z.1-z.2 ∉ apart (e n)}
  have hm : ∀ n, MeasurableSet (U n) := fun n ↦
    ((show Continuous (fun z : ℝ × ℝ ↦ |z.1-z.2|) by fun_prop).measurable measurableSet_Icc).compl
  have ha : Antitone U := by
    intro i j hij z hz hi
    have he : e j ≤ e i := by unfold e; gcongr
    exact hz ⟨he.trans hi.1,hi.2.trans (sub_le_sub_left he _)⟩
  have he : (ν.prod ν) (⋂ n, U n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_pairs hν] with z hz
    have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn,hn'⟩ := ((ht.eventually (gt_mem_nhds hz.1)).and
      (ht.eventually (gt_mem_nhds (sub_pos.mpr hz.2)))).exists
    exact fun hh ↦ Set.mem_iInter.mp hh n ⟨hn.le,le_sub_comm.mpr hn'.le⟩
  have hh := tendsto_measure_iInter_atTop (μ:=ν.prod ν)
    (fun n ↦ (hm n).nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he] at hh
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  rw [ENNReal.toReal_zero] at hr
  obtain ⟨n,hn⟩ := (hr.eventually (gt_mem_nhds hb)).exists
  exact ⟨e n,by unfold e; positivity,hn⟩

end PMix.Cascade
