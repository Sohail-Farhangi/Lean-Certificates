module
public import Szemeredi.ArrayRelative

/-! # Integrated cube inequality and collision estimate for local sampling -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Finset
open scoped BigOperators

namespace Szemeredi.Seeds

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype X]

def UnitTest (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ᵐ x ∂μ, |f x| ≤ 1

namespace UnitTest

variable {f g : Ω → ℝ}

theorem bit_test {A : Set Ω} (hA : MeasurableSet A) : UnitTest μ (bit A) :=
  ⟨measurable_const.indicator hA, Eventually.of_forall (abs_bit_le A)⟩

theorem mul (hf : UnitTest μ f) (hg : UnitTest μ g) :
    UnitTest μ (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x hx hy
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem pow (hf : UnitTest μ f) (n : ℕ) : UnitTest μ (fun x => f x ^ n) := by
  refine ⟨hf.1.pow_const _, ?_⟩
  filter_upwards [hf.2] with x hx
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

omit [Fintype X] in
theorem prod {F : X → Ω → ℝ} (s : Finset X) (h : ∀ i, UnitTest μ (F i)) :
    UnitTest μ (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨measurable_const, by simp⟩
  | @insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (h a).mul ih

theorem avg {F : X → Ω → ℝ} [Nonempty X] (h : ∀ i, UnitTest μ (F i)) :
    UnitTest μ (fun x => 𝔼 i, F i x) := by
  constructor
  · simp_rw [expect_eq_sum_div_card]
    exact (Finset.measurable_fun_sum _ fun i _ => (h i).1).div_const _
  · filter_upwards [ae_all_iff.mpr (fun i => (h i).2)] with x hx
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => hx i)

variable [IsProbabilityMeasure μ]

theorem integrable (hf : UnitTest μ f) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.1.aestronglyMeasurable (by simpa using hf.2)

theorem integral_le (hf : UnitTest μ f) : (∫ x, f x ∂μ) ≤ 1 := by
  have h := integral_mono_ae hf.integrable (integrable_const (1 : ℝ))
    (hf.2.mono fun x hx => le_trans (le_abs_self _) hx)
  simpa using h

theorem integral_avg {F : X → Ω → ℝ} (h : ∀ i, UnitTest μ (F i)) :
    (∫ x, 𝔼 i, F i x ∂μ) = 𝔼 i, ∫ x, F i x ∂μ := by
  simp_rw [expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => (h i).integrable)]

private theorem square (hf : UnitTest μ f) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have h : (∫ x, 2*c * f x - c^2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ :=
    integral_mono ((hf.integrable.const_mul (2*c)).sub (integrable_const _))
      (hf.pow 2).integrable fun x => by
        change 2*c * f x - c^2 ≤ f x ^ 2
        nlinarith [sq_nonneg (c - f x)]
  rw [integral_sub (hf.integrable.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  unfold c at h
  linarith

theorem integral_pow (hf : UnitTest μ f) (d : ℕ) :
    (∫ x, f x ∂μ) ^ (2^d) ≤ ∫ x, f x ^ (2^d) ∂μ := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    simp_rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hf.square _).trans (ih (hf.pow 2))

end UnitTest

def selectVertex {d : ℕ} (x y : Fin d → X) (α : Fin d → Bool) (i : Fin d) :=
  if α i then y i else x i

omit [Fintype X] in
theorem selectVertex_injective {d : ℕ} {x y : Fin d → X} (h : ∀ i, x i ≠ y i) :
    Function.Injective (selectVertex x y) := by
  intro a b h₀
  funext i
  have h₁ := congrFun h₀ i
  cases ha : a i <;> cases hb : b i <;>
    simp [selectVertex, ha, hb, h i, (h i).symm] at h₁ ⊢

private theorem avg_cons {Z : Type*} [Fintype Z] {d : ℕ} (f : (Fin (d+1) → Z) → ℝ) :
    (𝔼 x, f x) = 𝔼 r, 𝔼 y, f (Fin.cons r y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d+1) => Z)) _ _ (fun _ => rfl)).symm

private theorem prod_cons {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    (∏ x, f x) = ∏ y, (f (Fin.cons false y) * f (Fin.cons true y)) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (d+1) => Bool))
    (fun x => f (Fin.cons x.1 x.2)) f (fun _ => rfl), Fintype.prod_prod_type,
    Fintype.prod_bool, mul_comm, prod_mul_distrib]

omit [Fintype X] in
private theorem vertex_cons {d : ℕ} (x y : Fin d → X) (r s : X) (b : Bool) (α : Fin d → Bool) :
    selectVertex (Fin.cons r x) (Fin.cons s y) (Fin.cons b α) =
      Fin.cons (if b then s else r) (selectVertex x y α) := by
  funext i
  cases i using Fin.cases <;> simp [selectVertex]

theorem cubeMean_eq (d : ℕ) (a : (Fin d → X) → ℝ) :
    cubeMean d a = 𝔼 x, 𝔼 y, ∏ α, a (selectVertex x y α) := by
  induction d with
  | zero => simp [cubeMean]; exact congrArg a (Subsingleton.elim _ _)
  | succ d ih =>
    rw [cubeMean, avg_cons]
    refine expect_congr rfl fun r _ => ?_
    have hh : ∀ x, (𝔼 y, ∏ α, a (selectVertex (Fin.cons r x) y α)) =
        𝔼 s, 𝔼 y, ∏ α, a (selectVertex (Fin.cons r x) (Fin.cons s y) α) := fun _ => avg_cons _
    simp_rw [hh]
    rw [expect_comm univ univ (fun x s => 𝔼 y, ∏ α, a (selectVertex (Fin.cons r x)
      (Fin.cons s y) α))]
    refine expect_congr rfl fun s _ => ?_
    rw [ih]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    rw [prod_cons]
    simp only [vertex_cons, Bool.false_eq_true, ite_true, ite_false]


variable [IsProbabilityMeasure μ] [Nonempty X]

/-- Finite sampling estimate with the separated moments supplied
by independence of the innovations. -/
theorem integrated_cube_bound {d : ℕ} (a : (Fin d → X) → Ω → ℝ)
    (b : Fin d → (Fin d → X) → Ω → ℝ)
    (ha : ∀ x, UnitTest μ (a x)) (hb : ∀ i x, UnitTest μ (b i x))
    (ho : ∀ i x y, (∀ j, j ≠ i → x j = y j) → b i x = b i y)
    (hz : ∀ x y, (∀ i, x i ≠ y i) →
      (∫ w, ∏ α, a (selectVertex x y α) w ∂μ) = 0)
    {t : ℝ} (ht : ∀ x, (∫ w, a x w * ∏ i, b i x w ∂μ) = t) :
    t^(2^d) ≤ (d : ℝ) / Fintype.card X := by
  let F := fun x w => a x w * ∏ i, b i x w
  let G := fun x y w => ∏ α, a (selectVertex x y α) w
  have hF : ∀ x, UnitTest μ (F x) :=
    fun x => (ha x).mul (UnitTest.prod _ (fun i => hb i x))
  have hG : ∀ x y, UnitTest μ (G x y) :=
    fun x y => UnitTest.prod _ fun _ => ha _
  have h₁ : (∫ w, 𝔼 x, F x w ∂μ) = t := by
    rw [UnitTest.integral_avg hF]
    simp only [F, ht, Fintype.expect_const]
  rw [← h₁]
  refine ((UnitTest.avg hF).integral_pow d).trans ?_
  refine (integral_mono_ae ((UnitTest.avg hF).pow _).integrable
    (UnitTest.avg (fun x => UnitTest.avg (hG x))).integrable ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun x => (hb i x).2))] with w hw
    have h := cube_bound d (fun x => a x w) (fun i x => b i x w) hw
      (fun i x y he => congrFun (ho i x y he) w)
    rw [cubeMean_eq] at h
    exact h
  · rw [UnitTest.integral_avg (fun x => UnitTest.avg (hG x))]
    simp_rw [fun x => UnitTest.integral_avg (hG x)]
    exact collision_bound d _ (fun x y => (hG x y).integral_le) hz

end Szemeredi.Seeds
