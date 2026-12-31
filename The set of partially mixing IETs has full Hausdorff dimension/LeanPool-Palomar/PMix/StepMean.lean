module

public import PMix.WordLarge

/-! # Stationarity and logarithmic increments on words -/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {M N : Square k} {ι : Type*} [Fintype ι]
    {A : ι → Square k} {L : WalkLaw ι (Flag k δ)}
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ]

theorem increment_mul (hm : Admissible δ M) (hn : Admissible δ N)
    (z : Flag k δ) :
    increment (M*N) z = increment M z + increment N (advance hm z) :=
  z.2.1.log_flux_mul hm hn

def mean (L : WalkLaw ι (Flag k δ)) (μ : Measure (Flag k δ)) (A : ι → Square k) :=
  ∑ i, L.w i * ∫ z, increment (A i) z ∂μ

theorem step_mean (hL : L.push μ = μ) (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i)) :
    StepMean L.w (fun l ↦ average μ first transverseRow (multiply A l)) (mean L μ A) := by
  refine ⟨L.pos,L.sum,?_⟩
  intro w
  have hm := Admissible.words hA w
  have he (i : ι) : average μ first transverseRow (multiply A (i::w)) =
      (∫ z, increment (A i) z ∂μ) + ∫ z, increment (multiply A w) (L.move i z) ∂μ := by
    change (∫ z, increment (A i * multiply A w) z ∂μ) = _
    rw [ha]
    simp only [increment_mul (hA i) hm]
    exact integral_add (increment_integrable (hA i) μ)
      (((increment_cont hm).comp (advance_cont (hA i))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  simp only [he,mul_add,sum_add_distrib]
  rw [(L.fixed_iff μ).mp hL _ (increment_cont hm)]
  rfl

end PMix.Wedge
