module

public import Szemeredi.WalkMean
public import Szemeredi.Energy

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Szemeredi.Walk

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def event (μ : Measure X) [IsProbabilityMeasure μ] (E : G → Set X) : G →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun g => μ.real (E g)) 1 (by
    intro a b
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := E a),
      measureReal_nonneg (μ := μ) (s := E b), measureReal_le_one (μ := μ) (s := E a),
      measureReal_le_one (μ := μ) (s := E b)])

omit [Group G] in
theorem event_apply (E : G → Set X) (g : G) : event μ E g = μ.real (E g) := rfl

omit [MeasurableSpace X] in
private lemma ind_mul (A B : Set X) (x : X) :
    (A ∩ B).indicator (1 : X → ℝ) x = A.indicator 1 x * B.indicator 1 x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

private lemma energy_indicator {n : ℕ} (E : Fin n → Set X) (hE : ∀ i, MeasurableSet (E i))
    {A : Set X} (hA : MeasurableSet A) (t : Fin n → ℝ) :
    2 * ∑ i, t i * μ.real (A ∩ E i) -
      ∑ i, ∑ j, t i * t j * μ.real (E i ∩ E j) ≤ 1 := by
  let f (i : Fin n) := fun x => t i * (A ∩ E i).indicator (1 : X → ℝ) x
  let g (i j : Fin n) := fun x => t i * t j * (E i ∩ E j).indicator (1 : X → ℝ) x
  have hf : ∀ i, Integrable (f i) μ := fun i =>
    ((integrable_const (1 : ℝ)).indicator (hA.inter (hE i))).const_mul _
  have hg : ∀ i j, Integrable (g i j) μ := fun i j =>
    ((integrable_const (1 : ℝ)).indicator ((hE i).inter (hE j))).const_mul _
  have hs : ∀ i, Integrable (fun x => ∑ j, g i j x) μ :=
    fun i => integrable_finsetSum _ (fun j _ => hg i j)
  have hfi := integrable_finsetSum Finset.univ (fun i _ => hf i)
  have hgi := integrable_finsetSum Finset.univ (fun i _ => hs i)
  have h : ∀ x, 2 * ∑ i, f i x - ∑ i, ∑ j, g i j x ≤ 1 := by
    intro x
    let u : Fin n → ℝ := fun i => t i * (E i).indicator 1 x
    have eg : ∀ i j, g i j x = u i * u j := by
      intro i j
      unfold g u
      rw [ind_mul]
      ring
    have ef : ∀ i, f i x = A.indicator 1 x * u i := by
      intro i
      unfold f u
      rw [ind_mul]
      ring
    simp_rw [eg, ef, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
      nlinarith [sq_nonneg ((∑ i, u i) - 1)]
    · simp only [indicator_of_notMem hx, zero_mul, mul_zero]
      nlinarith [sq_nonneg (∑ i, u i)]
  have hi := integral_mono ((hfi.const_mul 2).sub hgi) (integrable_const (1 : ℝ)) h
  rw [integral_sub' (hfi.const_mul 2) hgi, integral_const_mul,
    integral_finsetSum _ (fun i _ => hf i), integral_finsetSum _ (fun i _ => hs i)] at hi
  simp_rw [show ∀ i, (∫ x, ∑ j, g i j x ∂μ) = ∑ j, ∫ x, g i j x ∂μ from
    fun i => integral_finsetSum _ (fun j _ => hg i j)] at hi
  simpa only [f, g, integral_const_mul,
    show ∀ i, (∫ x, (A ∩ E i).indicator 1 x ∂μ) = μ.real (A ∩ E i) from
      fun i => integral_indicator_one (hA.inter (hE i)),
    show ∀ i j, (∫ x, (E i ∩ E j).indicator 1 x ∂μ) = μ.real (E i ∩ E j) from
      fun i j => integral_indicator_one ((hE i).inter (hE j)),
    integral_const, probReal_univ, one_smul] using hi

/-- The estimate obtained by integrating a nonnegative square, first against the
system probability and then against the stationary mean. -/
theorem stationary_event {F : Finset G} (m : Stationary F)
    {A : Set X} (hA : MeasurableSet A) (B : G → Set X) (hB : ∀ g, MeasurableSet (B g))
    (hK : ∀ a b, ∀ h ∈ F,
      m.M (left h (event μ (fun g => B (a * g) ∩ B (b * g)))) =
        m.M (event μ (fun g => B (a * g) ∩ B (b * g))))
    (h : G) (hh : h ∈ F) :
    m.M (left h (event μ (fun g => A ∩ B g))) = m.M (event μ (fun g => A ∩ B g)) := by
  let c := event μ (fun g => A ∩ B g)
  let v (a : G) := m.M (left a c)
  let k (a b : G) := event μ (fun g => B (a * g) ∩ B (b * g))
  let K (a b : G) := m.M (k a b)
  have hv : ∀ g, ∑ w ∈ F, v (g*w) = F.card * v g := by
    intro g
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (m.step (left g c))
    exact congrArg m.M (by ext a; simp only [left_apply, mul_assoc])
  have hi : ∀ a b, ∀ w ∈ F, K (a*w) (b*w) = K a b := by
    intro a b w hw
    refine Eq.trans ?_ (hK a b w hw)
    exact congrArg m.M (by ext g; simp only [k, left_apply, event_apply, mul_assoc])
  have hd : ∀ a, K a a ≤ 1 := by
    intro a
    exact (m.mono (k a a) 1 (fun _ => measureReal_le_one)).trans m.normed.le
  have hb : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ), energy v K a t ≤ 1 := by
    intro n a t
    let W := (2 : ℝ) • (∑ i, t i • left (a i) c) -
      ∑ i, ∑ j, (t i * t j) • k (a i) (a j)
    have hW : ∀ g, W g ≤ (1 : G →ᵇ ℝ) g := by
      intro g
      simp only [W, sub_apply, smul_apply, sum_apply, smul_eq_mul, left_apply, c, k, event_apply]
      exact energy_indicator (fun i => B (a i * g)) (fun i => hB _) hA t
    have he : m.M W ≤ 1 := (m.mono W 1 hW).trans m.normed.le
    simpa only [W, energy, v, K, map_sub, map_sum, map_smul, smul_eq_mul] using he
  have hc : left 1 c = c := by ext g; simp only [left_apply, one_mul]
  have hr := stationary_coefficient hv hi hd hb 1 h hh
  simp only [v, one_mul, hc] at hr
  exact hr

end Szemeredi.Walk
