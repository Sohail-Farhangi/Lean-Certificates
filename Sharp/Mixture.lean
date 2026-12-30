module

public import Sharp.Riesz
public import Sharp.Optimal

/-! # Adding the optimal atom -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

open scoped ENNReal

def addAtom (b : ℝ) (ν : Measure Torus) : Measure Torus :=
  ENNReal.ofReal b • Measure.dirac 0 + ENNReal.ofReal (1-b) • ν

variable {b s : ℝ} {ν : Measure Torus} [IsProbabilityMeasure ν]

theorem addAtom_prob (hb : 0 ≤ b) (hb' : b ≤ 1) : IsProbabilityMeasure (addAtom b ν) := by
  constructor
  rw [addAtom,Measure.add_apply, Measure.smul_apply, Measure.smul_apply,measure_univ,measure_univ]
  simp only [smul_eq_mul,mul_one,← ENNReal.ofReal_add hb (sub_nonneg.mpr hb'),
    add_sub_cancel,ENNReal.ofReal_one]

theorem addAtom_mass (hb : 0 ≤ b) (hb' : b ≤ 1) : b ≤ (addAtom b ν).real {0} := by
  have := addAtom_prob (ν := ν) hb hb'
  have h : ENNReal.ofReal b ≤ addAtom b ν {0} := by
    simp only [addAtom,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_singleton _), smul_eq_mul, mul_one]
    exact le_add_right le_rfl
  simpa only [Measure.real, ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono (measure_ne_top _ _) h

omit [IsProbabilityMeasure ν] in
theorem addAtom_symm (b : ℝ) (hν : SymmetricLaw ν) : SymmetricLaw (addAtom b ν) := by
  unfold SymmetricLaw at *
  unfold addAtom
  rw [Measure.map_add _ _ measurable_neg,Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac,neg_zero,hν]

theorem hat_addAtom (hb : 0 ≤ b) (hb' : b ≤ 1) (k : ℤ) :
    hat (addAtom b ν) k = b + ((1-b : ℝ):ℂ) * hat ν k := by
  have hi (μ : Measure Torus) [IsFiniteMeasure μ] : Integrable (charT (-k)) μ :=
    (charT_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold hat addAtom
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal (sub_nonneg.mpr hb'),integral_dirac,
    charT_at_zero,Complex.real_smul,mul_one,Complex.real_smul]

theorem addAtom_zero (hs : 2 < s) {k : ℤ} (hk : hat ν k = -(alpha s:ℂ)) :
    hat (addAtom (beta s) ν) k = 0 := by
  have hb : beta s < 1 := by linarith [beta_lt hs]
  rw [hat_addAtom (beta_pos hs).le hb.le,hk,← beta_compl hs]
  have hn : ((1 - beta s:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hb).ne'
  rw [Complex.ofReal_div]
  field_simp
  ring

def Extremal (R : Set ℕ) (s : ℝ) : Prop :=
  (∀ t : ℝ, Nice R t ↔ s ≤ t) ∧ ¬ VdC R ∧
    ∃ μ : ProbabilityMeasure Torus, SymmetricLaw μ.toMeasure ∧
      (∀ r ∈ R, hat μ r = 0) ∧ μ.toMeasure.real {0} = beta s

theorem extremal_of_negative {R : Set ℕ} (hs : 2 < s) (hn : Nice R s)
    (hν : SymmetricLaw ν) (h : ∀ r ∈ R, hat ν r = -(alpha s:ℂ)) :
    Extremal R s := by
  have hb := (beta_pos hs).le
  have hb' : beta s ≤ 1 := by linarith [beta_lt hs]
  let μ : ProbabilityMeasure Torus := ⟨addAtom (beta s) ν, addAtom_prob hb hb'⟩
  have hz (r) (hr : r ∈ R) : hat μ r = 0 := addAtom_zero hs (h r hr)
  have hmass : beta s ≤ μ.toMeasure.real {0} := addAtom_mass hb hb'
  have ho := optimal_atom hs hn μ hz
  obtain ⟨ht,hv⟩ := sharp_exponent hs μ hz hmass
  exact ⟨fun t => ⟨fun e => le_of_not_gt fun h' => ht t h' e,hn.mono (Set.Subset.refl _)⟩,
    hv,μ,addAtom_symm _ hν,hz,le_antisymm ho hmass⟩

end Sharp
