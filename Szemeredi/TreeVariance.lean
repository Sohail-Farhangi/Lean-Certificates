module

public import Szemeredi.TreeMin

/-! # Word-count convergence by the second moment method -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Szemeredi.Tree
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_zero_of_summable (f : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n ω, 0 ≤ f n ω) (hs : Summable (fun n => ∫ ω, f n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (f n ω)
  have hm (n) : AEMeasurable (F n) μ := (hi n).aemeasurable.ennreal_ofReal
  have he (n) : (∫⁻ ω, F n ω ∂μ) = ENNReal.ofReal (∫ ω, f n ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))).symm
  have ht : (∫⁻ ω, ∑' n, F n ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) ht] with ω hω
  have h := (ENNReal.summable_toReal hω.ne).tendsto_atTop_zero
  simpa [F, ENNReal.toReal_ofReal (hn _ _)] using h

variable [IsProbabilityMeasure μ] {p : ℝ}

def centered (A : Set Ω) (p : ℝ) (ω : Ω) : ℝ := A.indicator 1 ω - p

theorem centered_product {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hma : μ.real A = p) (hmb : μ.real B = p) :
    Integrable (fun ω => centered A p ω * centered B p ω) μ ∧
    (∫ ω, centered A p ω * centered B p ω ∂μ) = μ.real (A ∩ B) - p^2 := by
  have he : (fun ω => centered A p ω * centered B p ω) =
      (fun ω => (A ∩ B).indicator 1 ω - A.indicator 1 ω * p - B.indicator 1 ω * p + p*p) := by
    funext ω
    by_cases hx : ω ∈ A <;> by_cases hy : ω ∈ B <;>
      simp [centered,hx,hy] <;> ring
  have hu : Integrable (1 : Ω → ℝ) μ := integrable_const _
  have h1 := hu.indicator (ha.inter hb)
  have h2 := (hu.indicator ha).mul_const p
  have h3 := (hu.indicator hb).mul_const p
  rw [he]
  refine ⟨((h1.sub h2).sub h3).add (integrable_const _),?_⟩
  have h12 : Integrable (fun ω => (A ∩ B).indicator 1 ω - A.indicator 1 ω * p) μ :=
    h1.sub h2
  have h123 : Integrable (fun ω => (A ∩ B).indicator 1 ω - A.indicator 1 ω * p -
      B.indicator 1 ω * p) μ := h12.sub h3
  rw [integral_add h123 (integrable_const _), integral_sub h12 h3,
    integral_sub h1 h2, integral_mul_const, integral_mul_const,integral_const,
    integral_indicator_one (ha.inter hb), integral_indicator_one ha, integral_indicator_one hb,
    hma,hmb]
  simp
  ring

def observed (A : G → Set Ω) (W : Finset G) (ω : Ω) : ℝ :=
  (∑ x ∈ W, (A x).indicator 1 ω) / (W.card : ℝ)

theorem variance_bound (A : G → Set Ω) (hm : ∀ x, MeasurableSet (A x))
    (hp : ∀ x, μ.real (A x) = p) (D : G → Finset G) {K : ℕ}
    (hk : ∀ x, (D x).card ≤ K)
    (hi : ∀ x y, y ∉ D x → μ.real (A x ∩ A y) = μ.real (A x) * μ.real (A y))
    (W : Finset G) (hw : 0 < W.card) :
    Integrable (fun ω => (observed A W ω - p)^2) μ ∧
      (∫ ω, (observed A W ω - p)^2 ∂μ) ≤ (K : ℝ) / W.card := by
  classical
  let Z x := centered (A x) p
  let C x y ω := Z x ω * Z y ω
  have hc (x y : G) : Integrable (C x y) μ :=
    (centered_product (hm x) (hm y) (hp x) (hp y)).1
  have hx (x : G) : Integrable (fun ω => ∑ y ∈ W, C x y ω) μ :=
    integrable_finsetSum W fun y _ => hc x y
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hw
  have hform : (fun ω => (observed A W ω - p)^2) =
      (fun ω => (∑ x ∈ W, ∑ y ∈ W, C x y ω) / (W.card : ℝ)^2) := by
    funext ω
    have he : observed A W ω - p = (∑ x ∈ W, Z x ω) / (W.card : ℝ) := by
      simp only [observed,Z,centered,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      field_simp
    rw [he,div_pow,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,C]
  rw [hform]
  refine ⟨(integrable_finsetSum W fun x _ => hx x).div_const _,?_⟩
  have hpoint (x y : G) : (∫ ω, C x y ω ∂μ) ≤ if y ∈ D x then 1 else 0 := by
    have he : (∫ ω, C x y ω ∂μ) = μ.real (A x ∩ A y) - p^2 :=
      (centered_product (hm x) (hm y) (hp x) (hp y)).2
    rw [he]
    split
    · exact (sub_le_self _ (sq_nonneg p)).trans measureReal_le_one
    · next hy => rw [hi x y hy,hp,hp,sq,sub_self]
  have hrow (x : G) : (∫ ω, ∑ y ∈ W, C x y ω ∂μ) ≤ (K : ℝ) := by
    rw [integral_finsetSum W (fun y _ => hc x y)]
    apply (Finset.sum_le_sum (s := W) (fun y _ => hpoint x y)).trans
    rw [Finset.sum_boole]
    have hsub : W.filter (fun y => y ∈ D x) ⊆ D x := fun _ hy => (Finset.mem_filter.mp hy).2
    exact_mod_cast (Finset.card_le_card hsub).trans (hk x)
  rw [integral_div,integral_finsetSum W (fun x _ => hx x)]
  have htotal := Finset.sum_le_sum (s := W) fun x _ => hrow x
  rw [Finset.sum_const,nsmul_eq_mul] at htotal
  apply (div_le_div_of_nonneg_right htotal (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

theorem observed_limit (A : G → Set Ω) (hm : ∀ x, MeasurableSet (A x))
    (hp : ∀ x, μ.real (A x) = p) (D : G → Finset G) {K : ℕ}
    (hk : ∀ x, (D x).card ≤ K)
    (hi : ∀ x y, y ∉ D x → μ.real (A x ∩ A y) = μ.real (A x) * μ.real (A y))
    (W : ℕ → Finset G) (hw : ∀ n, 0 < (W n).card)
    (hs : Summable (fun n => 1 / ((W n).card : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => observed A (W n) ω) atTop (𝓝 p) := by
  let f (n : ℕ) (ω : Ω) := (observed A (W n) ω - p)^2
  have hh (n) := variance_bound A hm hp D hk hi (W n) (hw n)
  have hsum : Summable (fun n => ∫ ω, f n ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => sq_nonneg _)) _
      (hs.mul_left (K : ℝ))
    exact fun n => by simpa [f,div_eq_mul_inv] using (hh n).2
  filter_upwards [ae_zero_of_summable f (fun n => (hh n).1) (fun _ _ => sq_nonneg _) hsum]
      with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Function.comp_def, f, Real.sqrt_sq_eq_abs,Real.dist_eq] using
    (Real.continuous_sqrt.tendsto 0).comp hω

end Szemeredi.Tree
