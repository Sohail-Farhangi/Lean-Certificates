module

public import PMix.WeakPush

/-! # Passing bounded varying observables to the limit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {M : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X}


def cutoff : BoundedContinuousFunction ℝ ℝ :=
  ⟨⟨fun x ↦ min 1 (max (-1) x), by fun_prop⟩,2,by
    intro x y
    change dist (min (1:ℝ) (max (-1) x)) (min 1 (max (-1) y)) ≤ _
    rw [Real.dist_eq,abs_le]
    constructor <;> grind⟩

omit [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X] in
theorem cutoff_law {m : ProbabilityMeasure X} {f : X → ℝ} (hf : Measurable f)
    (h : ∀ᵐ x ∂(m : Measure X), |f x| ≤ 1) :
    (∫ y, cutoff y ∂(m.map f : Measure ℝ)) = ∫ x, f x ∂(m : Measure X) := by
  change (∫ y, cutoff y ∂(m : Measure X).map f) = _
  rw [integral_map hf.aemeasurable cutoff.continuous.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  change min (1:ℝ) (max (-1) (f x)) = _
  rw [max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]

theorem integral {f : ℕ → X → ℝ} {g : X → ℝ}
    (ht : Tendsto M atTop (𝓝 m)) (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (bf : ∀ j, ∀ᵐ x ∂(M j : Measure X), |f j x| ≤ 1)
    (bg : ∀ᵐ x ∂(m : Measure X), |g x| ≤ 1)
    (h : ∀ᵐ x ∂(m : Measure X), Approaches f g x) :
    Tendsto (fun j ↦ ∫ x, f j x ∂(M j : Measure X)) atTop (𝓝 (∫ x, g x ∂(m : Measure X))) := by
  have hp := push (N := fun j ↦ (M j).map (f j)) (ν := m.map g)
    ht (fun j ↦ ⟨hf j,rfl⟩) ⟨hg,rfl⟩ h
  have ha := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp cutoff
  rw [cutoff_law hg bg] at ha
  exact ha.congr fun j ↦ cutoff_law (hf j) (bf j)

end PMix.Weak
