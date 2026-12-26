module
public import IET.ExtractionMeasurableSpace
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The kernel of finitely many measurable functions, modulo a varying measure -/

@[expose] public section
noncomputable section
namespace IET.Tests
open MeasureTheory Module ProbabilityTheory Extraction
open scoped ComplexConjugate Matrix
variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]

def gram (μ : Measure Y) (f : I → Y → ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∫ y, conj (f i y) * f j y ∂μ

theorem gram_kernel {μ : Measure Y} {f : I → Y → ℂ}
    (hi : ∀ i j, Integrable (fun y => conj (f i y) * f j y) μ) (v : I → ℂ) :
    gram μ f *ᵥ v = 0 ↔ ∀ᵐ y ∂μ, ∑ j, f j y * v j = 0 := by
  let g (y : Y) := ∑ j, f j y * v j
  have he (i : I) (y : Y) : conj (f i y) * g y = ∑ j, conj (f i y) * f j y * v j := by
    simp only [g,Finset.mul_sum,mul_assoc]
  have hh (i : I) : Integrable (fun y => conj (f i y) * g y) μ := by
    simp_rw [he]
    exact integrable_finsetSum _ fun j _ => (hi i j).mul_const _
  have hm (i : I) : (gram μ f *ᵥ v) i = ∫ y, conj (f i y) * g y ∂μ := by
    simp_rw [he]
    rw [integral_finsetSum _ (fun j _ => (hi i j).mul_const (v j))]
    simp only [Matrix.mulVec_apply_eq_sum, gram, Matrix.of_apply, integral_mul_const]
  constructor
  · intro h
    have he' (y : Y) : conj (g y) * g y =
        ∑ i, conj (v i) * (conj (f i y) * g y) := by
      unfold g
      rw [map_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
    have hg : Integrable (fun y => conj (g y) * g y) μ := by
      simp_rw [he']
      exact integrable_finsetSum _ fun i _ => (hh i).const_mul _
    have hz : (∫ y, conj (g y) * g y ∂μ) = 0 := by
      simp_rw [he']
      rw [integral_finsetSum _ (fun i _ => (hh i).const_mul (conj (v i)))]
      simp only [integral_const_mul, ← hm, h, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    have hr := (integral_re hg).trans (congrArg Complex.re hz)
    have hnn : ∀ᵐ y ∂μ, 0 ≤ (conj (g y) * g y).re :=
      Filter.Eventually.of_forall fun y => by
        rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
        exact Complex.normSq_nonneg _
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hg.re).mp hr] with y hy
    change g y = 0
    have heq : (conj (g y) * g y).re = 0 := hy
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re] at heq
    exact Complex.normSq_eq_zero.mp heq
  · intro h
    funext i
    rw [hm]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with y hy
    exact mul_eq_zero_of_right _ hy

def complex (X : Type*) [MeasurableSpace X] : Regular X ℂ where
  reg := Measurable
  const _ := measurable_const
  add := Measurable.add
  mul := Measurable.mul
  inv := Measurable.inv
  test h := h (measurableSet_singleton 0)
  glue h g s hs _ := by exact Measurable.ite hs h g

theorem reg_pi {K : Type*} [Field K] {J : Regular X K}
    {f : X → I → K} (hf : ∀ i, J.reg fun x => f x i) : J.Vec f := by
  classical
  have he : f = fun x => ∑ i, f x i • (Pi.single i (1 : K) : I → K) := by
    funext x j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Regular.Vec.sum _ _ fun i => (J.constant _).smul (hf i)

theorem reg_matrix {K : Type*} [Field K] [DecidableEq I] {J : Regular X K}
    {M : X → Matrix I I K} (hm : ∀ i j, J.reg fun x => M x i j) :
    J.Hom (fun x => (M x).toLin') := by
  intro v
  apply reg_pi
  intro i
  simp only [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
  exact J.sum _ _ fun j => J.mul (hm i j) (J.const (v j))

def scale (f : I → Y → ℂ) (y : Y) : ℝ := 1 + ∑ i, ‖f i y‖

def bounded (f : I → Y → ℂ) (i : I) (y : Y) : ℂ := f i y / scale f y

omit [MeasurableSpace Y] in
theorem scale_pos (f : I → Y → ℂ) (y : Y) : 0 < scale f y := by
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => norm_nonneg _)

omit [MeasurableSpace Y] in
theorem norm_bounded (f : I → Y → ℂ) (i : I) (y : Y) :
    ‖bounded f i y‖ ≤ 1 := by
  have h : ‖f i y‖ ≤ ∑ j, ‖f j y‖ :=
    Finset.single_le_sum (f := fun j => ‖f j y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  rw [bounded,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos f y),
    div_le_iff₀ (scale_pos f y),one_mul]
  unfold scale
  linarith

omit [MeasurableSpace Y] in
theorem bounded_iff (f : I → Y → ℂ) (v : I → ℂ) (y : Y) :
    ∑ i, bounded f i y * v i = 0 ↔ ∑ i, f i y * v i = 0 := by
  have hn : (scale f y : ℂ) ≠ 0 := by exact_mod_cast (scale_pos f y).ne'
  simp only [bounded,div_mul_eq_mul_div,← Finset.sum_div,div_eq_zero_iff,hn,or_false]

variable (κ : Kernel X Y) [IsFiniteKernel κ] (f : X → I → Y → ℂ)
    (hf : ∀ i, Measurable fun p : X × Y => f p.1 i p.2)
include hf

theorem measurable_bounded (i : I) :
    Measurable fun p : X × Y => bounded (f p.1) i p.2 := by
  unfold bounded scale
  exact (hf i).div (Complex.measurable_ofReal.comp
    (measurable_const.add (Finset.measurable_sum _ fun j _ => (hf j).norm)))

theorem reg_gram [DecidableEq I] :
    (complex X).Hom (fun x => (gram (κ x) (bounded (f x))).toLin') := by
  apply reg_matrix
  intro i j
  have hm : Measurable fun p : X × Y =>
      conj (bounded (f p.1) i p.2) * bounded (f p.1) j p.2 :=
    (Complex.continuous_conj.measurable.comp (measurable_bounded f hf i)).mul
      (measurable_bounded f hf j)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

theorem gram_iff (x : X) (v : I → ℂ) :
    gram (κ x) (bounded (f x)) *ᵥ v = 0 ↔ ∀ᵐ y ∂κ x, ∑ i, f x i y * v i = 0 := by
  refine (gram_kernel ?_ v).trans (Filter.eventually_congr
    (Filter.Eventually.of_forall (bounded_iff (f x) v)))
  intro i j
  have hb (i) : Measurable (bounded (f x) i) :=
    (measurable_bounded f hf i).comp (measurable_const.prodMk measurable_id)
  apply Integrable.mono' (integrable_const (1 : ℝ))
    ((Complex.continuous_conj.measurable.comp (hb i)).mul (hb j)).aestronglyMeasurable
  filter_upwards with y
  change ‖conj (bounded (f x) i y) * bounded (f x) j y‖ ≤ 1
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right (norm_bounded _ _ _) (norm_nonneg _)).trans
    (by rw [one_mul]; exact norm_bounded _ _ _)

end IET.Tests
end
