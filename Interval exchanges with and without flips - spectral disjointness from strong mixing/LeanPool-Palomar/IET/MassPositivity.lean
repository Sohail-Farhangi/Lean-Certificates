module

public import IET.MassUnique

/-! # Order and conjugation for weak-limit densities -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ComplexConjugate ComplexOrder

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} {l : Filter ℕ} {g h : ℕ → X → ℂ} {j : X → ℂ}

omit [BorelSpace X] in
theorem AC.congr_eventually (hg : AC μ l g j) (hi : ∀ n, Integrable (h n) μ)
    (he : ∀ᶠ n in l, g n =ᵐ[μ] h n) : AC μ l h j := by
  obtain ⟨ρ, hr, hs, ht⟩ := hg.control
  refine ⟨hi, hg.density, ρ, hr, hs, fun φ => ?_⟩
  obtain ⟨z, hz, hb⟩ := ht φ
  refine ⟨z, hz.congr' ?_, hb⟩
  filter_upwards [he] with n hn
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [hx]

omit [BorelSpace X] in
theorem AC.conjugate (hg : AC μ l g j) :
    AC μ l (fun n x => conj (g n x)) (fun x => conj (j x)) := by
  obtain ⟨ρ, hr, hs, ht⟩ := hg.control
  refine ⟨fun n => Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg.term n),
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hg.density,
    ρ, hr, hs, fun φ => ?_⟩
  obtain ⟨z, hz, hb⟩ := ht (star φ)
  have he (f : X → ℂ) :
      (∫ x, φ x * conj (f x) ∂μ) = conj (∫ x, (star φ) x * f x ∂μ) := by
    rw [← integral_conj]
    apply integral_congr_ae
    exact .of_forall fun x => by
      change φ x * conj (f x) = conj (conj (φ x) * f x)
      rw [map_mul, starRingEnd_self_apply]
  refine ⟨conj z, ?_, ?_⟩
  · simp_rw [he]
    exact (Complex.continuous_conj.tendsto z).comp hz
  · rw [he, ← map_sub, Complex.norm_conj]
    refine hb.trans_eq (integral_congr_ae (.of_forall fun x => ?_))
    exact Complex.norm_conj (φ x)

/-- A positive weak limit has nonnegative density. The needed mass
bound is automatic along the common ultrafilter by testing against 1. -/
theorem AC.nonneg [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [IsFiniteMeasure μ]
    {u : Ultrafilter ℕ} (hg : AC μ u g j) (hp : ∀ n, 0 ≤ᵐ[μ] g n) : 0 ≤ᵐ[μ] j := by
  obtain ⟨ρ, _, _, ht⟩ := hg.control
  obtain ⟨z, hz, _⟩ := ht 1
  let C := ‖z‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have hb : ∀ᶠ n in u, (∫ x, ‖g n x‖ ∂μ) ≤ C := by
    filter_upwards [hz.norm.eventually (gt_mem_nhds (show ‖z‖ < C by unfold C; linarith))]
      with n hn
    have he : (∫ x, (1 : X →ᵇ ℂ) x * g n x ∂μ) = ((∫ x, ‖g n x‖ ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hp n] with x hx
      change (1 : ℂ) * g n x = _
      rw [one_mul]
      exact Complex.eq_coe_norm_of_nonneg hx
    change ‖∫ x, (1 : X →ᵇ ℂ) x * g n x ∂μ‖ < C at hn
    rw [he, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hn
    exact hn.le
  let f (n : ℕ) (x : X) := if (∫ y, ‖g n y‖ ∂μ) ≤ C then ‖g n x‖ else 0
  have hi (n : ℕ) : Integrable (f n) μ := by
    unfold f
    split_ifs
    · exact (hg.term n).norm
    · exact integrable_zero _ _ _
  have hp' (n : ℕ) : 0 ≤ᵐ[μ] f n := by
    apply Eventually.of_forall
    intro x
    unfold f
    split_ifs <;> simp
  have hb' (n : ℕ) : (∫ x, f n x ∂μ) ≤ C := by
    unfold f
    split_ifs with h
    · exact h
    · simpa using hC.le
  obtain ⟨ν, _, hc⟩ := compact_limit u hi hp' hb'
  have hg' : AC μ u (fun n x => f n x) j := by
    refine hg.congr_eventually (fun n => (hi n).ofReal) ?_
    filter_upwards [hb] with n hn
    filter_upwards [hp n] with x hx
    simpa [f, hn] using Complex.eq_coe_norm_of_nonneg hx
  filter_upwards [hg'.unique (hc.ac hi hp')] with x hx
  rw [hx]
  exact Complex.zero_le_real.mpr ENNReal.toReal_nonneg

end IET.Mass
end
