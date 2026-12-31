module

public import PMix.WalkLaw
public import PMix.Occupation
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # The finite transition operator and the law after a finite walk -/
@[expose] public section
noncomputable section
open MeasureTheory BoundedContinuousFunction Finset
namespace PMix.Window.WalkLaw

variable {X ι : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (L : WalkLaw ι X)

def after : ℕ → X → ProbabilityMeasure X
  | 0, x => ⟨Measure.dirac x,inferInstance⟩
  | n+1,x => ⟨L.push (after n x),inferInstance⟩

def combine (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x ↦ ∑ i, L.w i * f i x,
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hf i)⟩

theorem integrate (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    ∫ x, L.combine f hf x ∂μ = ∑ i, L.w i * ∫ x, f i x ∂μ := by
  change (∫ x, ∑ i, L.w i * f i x ∂μ) = _
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun i _ ↦ ((hf i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

def op (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  L.combine (fun i x ↦ f (L.move i x)) (fun i ↦ f.continuous.comp (L.cont i))

theorem step (f : X →ᵇ ℝ) (n : ℕ) (x : X) :
    ∫ z, L.op f z ∂(L.after n x) = ∫ z, f z ∂(L.after (n+1) x) := by
  change _ = ∫ z, f z ∂(L.push (L.after n x))
  rw [op,L.integrate,L.push_integral _ f.continuous]

theorem stationary {μ : ProbabilityMeasure X}
    (h : ∀ f : X →ᵇ ℝ, (∫ x, L.op f x ∂μ) = ∫ x, f x ∂μ) :
    L.push μ = μ := by
  apply (L.fixed_iff μ).mpr
  intro f hf
  have he := h (mkOfCompact ⟨f,hf⟩)
  rw [op,L.integrate] at he
  exact he

end PMix.Window.WalkLaw
