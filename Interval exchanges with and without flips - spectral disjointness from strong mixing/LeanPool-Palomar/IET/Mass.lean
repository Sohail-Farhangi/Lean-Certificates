module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! # Lower mass from a nonzero adjoint image

Use the single bounded test min(1, ‖k‖) instead of choosing a level set of
the nonzero vector. If ‖k‖² ≤ f² g and M is large, the test is bounded by
M f + g / M². Only a uniform first moment of g is needed.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

theorem clipped_bound {f g t M : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hM : 0 < M)
    (he : t ^ 2 ≤ f ^ 2 * g) : min 1 t ≤ M * f + g / M ^ 2 := by
  rcases le_total g (M ^ 2) with hl | hl
  · have hsq : t ^ 2 ≤ (M * f) ^ 2 := by
      rw [mul_pow, mul_comm]
      exact he.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
    have ht : t ≤ M * f := le_of_sq_le_sq hsq (by positivity)
    exact (min_le_right _ _).trans (ht.trans (le_add_of_nonneg_right (by positivity)))
  · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hl)

theorem min_norm_integral_pos [IsFiniteMeasure μ] {k : Lp ℂ 2 μ} (hk : k ≠ 0) :
    0 < ∫ x, min 1 ‖k x‖ ∂μ := by
  have hi : Integrable (fun x => min 1 ‖k x‖) μ :=
    (integrable_const (1 : ℝ)).inf ((Lp.memLp k).integrable (by norm_num)).norm
  have hn : 0 ≤ᵐ[μ] (fun x => min 1 ‖k x‖) := .of_forall fun _ => le_min zero_le_one (norm_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun hz => hk ?_
  apply Lp.ext
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz.symm, Lp.coeFn_zero ℂ 2 μ]
    with x hx he
  rw [he, Pi.zero_apply]
  by_contra h
  exact (lt_min zero_lt_one (norm_pos_iff.mpr h)).ne' hx

/-- Positive lower bound at a fixed state. The vector k need not have any
measurable dependence on that state. -/
theorem local_lower [IsFiniteMeasure μ] {k : Lp ℂ 2 μ} (hk : k ≠ 0)
    {f g : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hg : ∀ n, Integrable (g n) μ) (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x ∧ 0 ≤ g n x)
    {C : ℝ} (hb : ∀ n, (∫ x, g n x ∂μ) ≤ C)
    (he : ∀ n, ∀ᵐ x ∂μ, ‖k x‖ ^ 2 ≤ (f n x) ^ 2 * g n x) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, f n x ∂μ := by
  let m := ∫ x, min 1 ‖k x‖ ∂μ
  have hm : 0 < m := min_norm_integral_pos hk
  obtain ⟨M, hM, hc⟩ : ∃ M : ℝ, 0 < M ∧ C / M ^ 2 < m / 2 := by
    have ht : Tendsto (fun M : ℝ => C / M ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds (half_pos hm)))).exists
  have hi : Integrable (fun x => min 1 ‖k x‖) μ :=
    (integrable_const (1 : ℝ)).inf ((Lp.memLp k).integrable (by norm_num)).norm
  refine ⟨m / 2 / M, by positivity, fun n => ?_⟩
  have hle : m ≤ ∫ x, M * f n x + g n x / M ^ 2 ∂μ := by
    apply integral_mono_ae hi (((hf n).const_mul _).add ((hg n).div_const _))
    filter_upwards [he n, hpos n] with x hx hp
    exact clipped_bound hp.1 hp.2 hM hx
  rw [integral_add ((hf n).const_mul _) ((hg n).div_const _), integral_const_mul,
    integral_div] at hle
  rw [div_le_iff₀ hM, mul_comm]
  linarith [div_le_div_of_nonneg_right (hb n) (sq_nonneg M)]

/-- The squared L² norm of the vector represented by an Lp element. -/
theorem integral_sq (v : Lp ℂ 2 μ) : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
  have h := integral_re (L2.integrable_inner (𝕜 := ℂ) v v)
  rw [← L2.inner_def] at h
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

variable [Fintype ι]

/-- Pointwise Cauchy-Schwarz estimate for one column of the adjoint
identity, in the scaling used by the prefix products. -/
theorem adjoint_bound {k : ℂ} (v w : ι → ℂ) (h : k = ∑ j, conj (v j) * w j)
    {f b δ : ℝ} (hδ : 0 < δ) (hf : δ * ∑ j, ‖v j‖ ^ 2 ≤ b * f ^ 2) :
    ‖k‖ ^ 2 ≤ f ^ 2 * ((b / δ) * ∑ j, ‖w j‖ ^ 2) := by
  have h₁ : ‖k‖ ≤ ∑ j, ‖v j‖ * ‖w j‖ := by
    rw [h]
    exact (norm_sum_le _ _).trans_eq (by simp)
  have h₂ : ∑ j, ‖v j‖ ^ 2 ≤ b * f ^ 2 / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact hf
  calc
    _ ≤ (∑ j, ‖v j‖ * ‖w j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₁ _
    _ ≤ (∑ j, ‖v j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖v j‖) (fun j => ‖w j‖)
    _ ≤ (b * f ^ 2 / δ) * ∑ j, ‖w j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

/-- The normalized Frobenius norm, with output widths w, input widths v,
and total time expansion b. -/
def size (B : Matrix ι ι ℂ) (w v : ι → ℝ) (b : ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, w j / (b * v i) * ‖B j i‖ ^ 2)

theorem size_column (B : Matrix ι ι ℂ) {w v : ι → ℝ} {b δ : ℝ}
    (hb : 0 < b) (hv : ∀ i, 0 < v i) (hδ : 0 < δ) (hw : ∀ i j, δ * v i ≤ w j) (i : ι) :
    δ * ∑ j, ‖B j i‖ ^ 2 ≤ b * size B w v b ^ 2 := by
  have hp (i j : ι) : 0 ≤ w j / (b * v i) * ‖B j i‖ ^ 2 :=
    mul_nonneg (div_nonneg ((mul_pos hδ (hv i)).le.trans (hw i j))
      (mul_pos hb (hv i)).le) (sq_nonneg _)
  rw [size, Real.sq_sqrt (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hp i j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun k => ∑ j, w j / (b * v k) * ‖B j k‖ ^ 2)
      (fun k _ => Finset.sum_nonneg fun j _ => hp k j) (Finset.mem_univ i)) hb.le)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hvi := hv i
  field_simp
  exact hw i j

/-- The exact adjoint identity and its norm estimate give a positive
uniform lower bound for the first moment at this state. -/
theorem adjoint_lower [IsFiniteMeasure μ] (B : ℕ → X → Matrix ι ι ℂ)
    (k : ι → Lp ℂ 2 μ) (kn : ℕ → ι → Lp ℂ 2 μ)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {w : ℕ → ι → ℝ} {v : ι → ℝ} {δ C : ℝ} (hv : ∀ i, 0 < v i)
    (hδ : 0 < δ) (hw : ∀ n i j, δ * v i ≤ w n j)
    (hk : ∃ i, k i ≠ 0)
    (he : ∀ n, ∀ᵐ x ∂μ, ∀ i, k i x = ∑ j, conj (B n x j i) * kn n j x)
    (hkn : ∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C)
    (hi : ∀ n, Integrable (fun x => size (B n x) (w n) v (b n)) μ) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, size (B n x) (w n) v (b n) ∂μ := by
  obtain ⟨i, hi'⟩ := hk
  let g (n : ℕ) (x : X) := b n / δ * ∑ j, ‖kn n j x‖ ^ 2
  have hg (n : ℕ) (j : ι) : Integrable (fun x => ‖kn n j x‖ ^ 2) μ :=
    (Lp.memLp (kn n j)).norm.integrable_sq
  refine local_lower (g := g) (C := C / δ) hi' hi
    (fun n => (integrable_finsetSum _ (fun j _ => hg n j)).const_mul _) ?_ ?_ ?_
  · intro n
    exact .of_forall fun _ => ⟨Real.sqrt_nonneg _, mul_nonneg (div_nonneg (hb n).le hδ.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  · intro n
    unfold g
    rw [integral_const_mul, integral_finsetSum _ (fun j _ => hg n j)]
    simp_rw [integral_sq]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hkn n) hδ.le
  · intro n
    filter_upwards [he n] with x hx
    exact adjoint_bound (fun j => B n x j i) (fun j => kn n j x) (hx i) hδ
      (size_column (B n x) (hb n) hv hδ (hw n) i)

end IET.Mass
end
