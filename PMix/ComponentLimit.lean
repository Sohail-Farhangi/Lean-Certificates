module

public import PMix.ComponentPull
public import PMix.ComponentSum
public import PMix.ComponentGap

/-! # Simultaneous limits of all near-minimizing sequences -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter PMix.Observation
open scoped Topology
variable {X I : Type*} [MeasurableSpace X] {T : I → X → X}
    {μ : Measure X} {A : Set X} {f g : X → ℝ}

variable [IsProbabilityMeasure μ]

variable {F G : ℕ → X → ℝ}

theorem near_summable (h : ∀ n, Near μ T A n (F n)) (k : ∀ n, Near μ T A n (G n))
    (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, Summable (fun n ↦ |F n x - G n x|) := by
  refine summable_ae (F := fun n x ↦ |F n x - G n x|)
    (fun n ↦ (((h n).avg.integrable hm ha).sub ((k n).avg.integrable hm ha)).abs)
    (fun _ _ ↦ abs_nonneg _) ?_
  exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (fun n ↦ (h n).gap (k n) hm ha)
    ((summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 3)

theorem near_limit (h : ∀ n, Near μ T A n (F n))
    (hm : ∀ i, Measurable (T i)) (ha : MeasurableSet A) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (limsup (fun n ↦ F n x) atTop)) := by
  filter_upwards [near_summable h (G := fun n ↦ F (n+1)) (fun n ↦ (h _).prev) hm ha]
    with x hx
  have hc : CauchySeq (fun n ↦ F n x) :=
    cauchySeq_of_summable_dist (by simpa only [Real.dist_eq] using hx)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  rw [hy.limsup_eq]
  exact hy

end PMix.Components
