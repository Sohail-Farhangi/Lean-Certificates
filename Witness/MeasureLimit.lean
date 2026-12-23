module
public import Witness.Blocks
/-! Passing from a.e. agreement to the weights in a weak operator limit. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
open scoped Topology
variable {X α : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

open scoped symmDiff

theorem law_limit {l : Filter α} [l.IsCountablyGenerated] {E F : α → Set X}
    (he : ∀ i, MeasurableSet (E i)) (hf : ∀ i, MeasurableSet (F i))
    (h : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ E i ↔ x ∈ F i)
    {b : ℝ} (ht : Tendsto (fun i => μ.real (F i)) l (𝓝 b)) :
    Tendsto (fun i => μ.real (E i)) l (𝓝 b) := by
  let D := fun i => E i ∆ F i
  have hm (i) : MeasurableSet (D i) := (he i).symmDiff (hf i)
  have hd : Tendsto (fun i => ∫ x, (D i).indicator (1 : X → ℝ) x ∂μ) l
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact .of_forall fun i => (measurable_one.indicator (hm i)).aestronglyMeasurable
    · exact .of_forall fun i => .of_forall fun x => by
        by_cases hx : x ∈ D i <;> simp [hx]
    · exact integrable_const _
    · filter_upwards [h] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hx] with i hi
      apply indicator_of_notMem
      change ¬ ((x ∈ E i ∧ x ∉ F i) ∨ x ∈ F i ∧ x ∉ E i)
      tauto
  simp_rw [integral_zero,integral_indicator_one (hm _)] at hd
  have hu : Tendsto (fun i => μ.real (E i) - μ.real (F i)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hd
    exact .of_forall fun i => by rw [Real.norm_eq_abs]; exact set_distance _ _ _
  simpa using hu.add ht

theorem Clock.column_limit (C : Clock X) {T : ℕ → Tile}
    {A : Set (X × ZMod 2)} (ha : MeasurableSet A)
    {I : ℕ × ℕ → Finset ℕ} (hi : ∀ p, I p ⊆ Finset.range (C.radix p.1))
    {a : ℝ} (ht : Tendsto (fun p => C.weight p.1 (I p)) (blocks T) (𝓝 a)) :
    Tendsto (fun p => C.law.real (C.col p.1 (I p) ∩ A)) (blocks T) (𝓝 (a * C.law.real A)) := by
  have h : Tendsto (fun p => C.law.real (C.col p.1 (I p) ∩ A)
      - C.weight p.1 (I p) * C.law.real A) (blocks T) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    filter_upwards [(blocks_fst T).eventually (C.asymptotic ha hd)] with p hp
    rw [Real.dist_eq,sub_zero]
    exact hp _ (hi p)
  simpa using h.add (ht.mul_const (C.law.real A))

end Witness
