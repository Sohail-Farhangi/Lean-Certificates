module

public import PMix.ReadShared

/-! # Near collisions of a scalar observable under two independent draws -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

def close (f : X → ℝ) (r : ℝ) := {z : X × X | |f z.1 - f z.2| ≤ r}

def mass (m : Measure X) (f : X → ℝ) (r : ℝ) := (m.prod m).real (close f r)

theorem mclose (hf : Measurable f) (r : ℝ) : MeasurableSet (close f r) :=
  measurableSet_le (continuous_abs.measurable.comp
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd))) measurable_const

theorem sparse (hf : Measurable f) (ha : ∀ c, ∀ᵐ x ∂m, f x ≠ c) {b : ℝ} (hb : 0 < b) :
    ∃ n : ℕ, mass m f (1/((n:ℝ)+1)) < b := by
  let r := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have hz : (m.prod m) (close f 0) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    apply (Measure.ae_prod_iff_ae_ae (mclose hf 0).compl).mpr
    refine .of_forall fun x ↦ ?_
    filter_upwards [ha (f x)] with y hy using not_le.mpr (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy)))
  have hsub : (⋂ n, close f (r n)) ⊆ close f 0 := fun z h ↦
    show |f z.1 - f z.2| ≤ (0:ℝ) from ge_of_tendsto
      (show Tendsto r atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
      (Eventually.of_forall fun j ↦ mem_iInter.mp h j)
  have hanti : Antitone (fun n ↦ close f (r n)) := by
    intro i j hij z h
    exact le_trans (show |f z.1 - f z.2| ≤ r j from h) (by unfold r; gcongr)
  have ht := tendsto_measure_iInter_atTop (μ := m.prod m)
    (fun i ↦ (mclose hf (r i)).nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
  rw [measure_mono_null hsub hz] at ht
  have hv := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hv
  exact (hv.eventually (gt_mem_nhds hb)).exists

end PMix.Isolation
