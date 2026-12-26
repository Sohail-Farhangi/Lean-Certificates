module

public import IET.MassAC

/-! # The absolutely continuous part respects transport and finite sums -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} {l : Filter ℕ} {g : ℕ → X → ℂ} {j : X → ℂ}

omit [BorelSpace X] in
theorem AC.zero : AC μ l (fun _ _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => integrable_zero _ _ _, integrable_zero _ _ _, 0, inferInstance,
    Measure.MutuallySingular.zero_left, fun φ => ⟨0, ?_, ?_⟩⟩
  · simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := l))
  · simp

theorem AC.sum {f : ι → ℕ → X → ℂ} {k : ι → X → ℂ} (s : Finset ι)
    (h : ∀ i, AC μ l (f i) (k i)) :
    AC μ l (fun n x => ∑ i ∈ s, f i n x) (fun x => ∑ i ∈ s, k i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (AC.zero (μ := μ) (l := l))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

/-- Pulling each density back by a measure-preserving homeomorphism
pulls its absolutely continuous limit density back by the same map. -/
theorem AC.comp (hg : AC μ l g j) {T : X ≃ₜ X} (hT : MeasurePreserving T μ μ) :
    AC μ l (fun n x => g n (T x)) (fun x => j (T x)) := by
  obtain ⟨ρ, hr, hs, hc⟩ := hg.control
  have hT' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm T.toMeasurableEquiv hT
  have hs' := T.symm.measurableEmbedding.mutuallySingular_map hs
  rw [hT'.map_eq] at hs'
  refine ⟨fun n => hT.integrable_comp_of_integrable (hg.term n),
    hT.integrable_comp_of_integrable hg.density,
    ρ.map T.symm, inferInstance, hs', fun φ => ?_⟩
  let ψ := φ.compContinuous ⟨T.symm, T.symm.continuous⟩
  have he (f : X → ℂ) :
      (∫ x, φ x * f (T x) ∂μ) = ∫ x, ψ x * f x ∂μ := by
    refine Eq.trans ?_ (hT.integral_comp T.measurableEmbedding (fun x => ψ x * f x))
    apply integral_congr_ae
    exact .of_forall fun x => by
      change φ x * f (T x) = φ (T.symm (T x)) * f (T x)
      rw [T.symm_apply_apply]
  obtain ⟨z, hz, hb⟩ := hc ψ
  simp_rw [he]
  refine ⟨z, hz, hb.trans_eq ?_⟩
  exact (integral_map_equiv T.symm.toMeasurableEquiv (fun x => ‖φ x‖)).symm

end IET.Mass
end
