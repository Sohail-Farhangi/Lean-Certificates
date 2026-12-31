module

public import PMix.WalkOperator

/-! # Finite-time consequences of positivity for every invariant law -/
@[expose] public section
noncomputable section
open MeasureTheory BoundedContinuousFunction Finset Filter Set
namespace PMix.Window.WalkLaw

variable {X ι : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (L : WalkLaw ι X)

theorem iterate_integral (f : X →ᵇ ℝ) (n : ℕ) (x : X) :
    ∫ z, f z ∂(L.after n x) = (L.op^[n] f) x := by
  induction n generalizing f with
  | zero =>
    change ∫ z, f z ∂(Measure.dirac x) = f x
    exact integral_dirac _ _
  | succ n ih =>
    rw [← L.step,ih,Function.iterate_succ_apply]

theorem floor_positive (g : X →ᵇ ℝ) (h : ∀ μ : ProbabilityMeasure X,
    L.push μ = μ → 0 < ∫ z, g z ∂μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ μ : ProbabilityMeasure X,
      (∀ f : X →ᵇ ℝ, (∫ z, L.op f z ∂μ) = ∫ z, f z ∂μ) → a ≤ ∫ z, g z ∂μ := by
  let s := {μ : ProbabilityMeasure X | ∀ f : X →ᵇ ℝ, (∫ z, L.op f z ∂μ) = ∫ z, f z ∂μ}
  have he (f : X →ᵇ ℝ) : Continuous (fun μ : ProbabilityMeasure X ↦ ∫ z, f z ∂μ) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  have hc : IsCompact s := by
    apply IsClosed.isCompact
    simp only [s,ofPred_forall]
    exact isClosed_iInter fun f ↦ isClosed_eq (he (L.op f)) (he f)
  by_cases hn : s.Nonempty
  · obtain ⟨μ,hμ,hmin⟩ := hc.exists_isMinOn hn (he g).continuousOn
    exact ⟨_,h μ (L.stationary hμ),fun _ hν ↦ hmin hν⟩
  · exact ⟨1,one_pos,fun μ hμ ↦ (hn ⟨μ,hμ⟩).elim⟩

theorem eventual (g : X →ᵇ ℝ) (h : ∀ μ : ProbabilityMeasure X,
    L.push μ = μ → 0 < ∫ z, g z ∂μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ x,
      n*a ≤ ∑ j ∈ Finset.range n, (L.op^[j] g) x := by
  obtain ⟨a,ha,hs⟩ := L.floor_positive g h
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [uniform_drift L.op L.after L.step g ha hs] with n hn x
  simpa only [L.iterate_integral,mul_div_assoc] using hn x

end PMix.Window.WalkLaw
