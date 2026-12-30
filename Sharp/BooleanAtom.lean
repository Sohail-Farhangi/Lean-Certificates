module

public import Sharp.BooleanProduct

/-! # Attainment of the optimal mass in the Boolean character model -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

theorem boolean_atom_attained {s : ℝ} (hs : 2 < s) :
    ∃ σ : Measure BoolDual, IsProbabilityMeasure σ ∧
      (∀ r ∈ boolFamily s, (∫ ω, chi r ω ∂σ) = 0) ∧ σ.real {0} = beta s := by
  obtain ⟨ν,hν,hχ⟩ := negative_boolean hs
  have hb := (beta_pos hs).le
  have hb' : beta s < 1 := by linarith [beta_lt hs]
  let σ := mix (Measure.dirac 0) ν (beta s)
  have hσ : IsProbabilityMeasure σ := mix_prob _ _ hb hb'.le
  have hi (r) (μ : Measure BoolDual) [IsProbabilityMeasure μ] : Integrable (chi r) μ :=
    Integrable.of_bound (chi_meas r).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,chi,abs_sgn])
  have hz (r) (hr : r ∈ boolFamily s) : (∫ ω, chi r ω ∂σ) = 0 := by
    unfold σ
    rw [mix_integral _ _ hb hb'.le (hi r _) (hi r _),integral_dirac,chi_trivial,hχ _ hr,
      ← beta_compl hs]
    have hne := (sub_pos.mpr hb').ne'
    field_simp
    ring
  refine ⟨σ,hσ,hz,le_antisymm (boolean_atom_optimal hs (boolean_nice hs) σ hz) ?_⟩
  have h : ENNReal.ofReal (beta s) ≤ σ {0} := by
    simp only [σ,mix,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_singleton _), smul_eq_mul,mul_one]
    exact le_add_right le_rfl
  simpa only [Measure.real,ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono (measure_ne_top _ _) h

end Sharp
