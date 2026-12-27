module
public import Szemeredi.Prediction
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Predicting one symbol of a compressible array from previous symbols
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Finset

namespace Szemeredi.Seeds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  (E : ι → ℕ → Bool) {X Y : Ω → ℕ → Bool}

theorem measurable_forecast (n : ℕ) (h : ∀ j < n, Measurable (fun x => X x j)) :
    Measurable (fun x => forecast E (X x) n) := by
  let p : Ω → Fin n → Bool := fun x i => X x i
  let g : (Fin n → Bool) → Bool :=
    fun y => forecast E (fun j => if hj : j < n then y ⟨j, hj⟩ else false) n
  have he : (fun x => forecast E (X x) n) = g ∘ p := by
    funext x
    apply forecast_congr
    intro j hj
    simp [p, hj]
  rw [he]
  exact (measurable_of_finite g).comp (Measurable.of_eval fun i => h i i.isLt)

theorem measurable_mismatch {a b : Ω → Bool} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | a x ≠ b x} := by
  exact (measurableSet_eq_fun ha hb).compl

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem missed_mean (N : ℕ) (hX : ∀ j < N, Measurable (fun x => X x j))
    (hY : ∀ j < N, Measurable (fun x => Y x j)) :
    Integrable (fun x => (misses (Y x) (X x) N : ℝ)) μ ∧
    (∫ x, (misses (Y x) (X x) N : ℝ) ∂μ) =
      ∑ j ∈ range N, μ.real {x | Y x j ≠ X x j} := by
  let D := fun j => {x | Y x j ≠ X x j}
  have hD : ∀ j ∈ range N, MeasurableSet (D j) :=
    fun j hj => measurable_mismatch (hY j (mem_range.mp hj)) (hX j (mem_range.mp hj))
  let f := fun j => (D j).indicator (1 : Ω → ℝ)
  have hf : ∀ j ∈ range N, Integrable (f j) μ :=
    fun j hj => (integrable_const (1 : ℝ)).indicator (hD j hj)
  have he : (fun x => (misses (Y x) (X x) N : ℝ)) = fun x => ∑ j ∈ range N, f j x := by
    funext x
    simp only [misses, Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : Y x j = X x j <;> simp [f, D, h]
  rw [he, integral_finsetSum _ hf]
  exact ⟨integrable_finsetSum _ hf, sum_congr rfl fun j hj => integral_indicator_one (hD j hj)⟩

/-- Every family of binary codewords and measurable approximations chosen
from it gives a predictor with small error at some position. -/
theorem small_prediction (N L : ℕ) (hc : Fintype.card ι ≤ 2 ^ L)
    (hX : ∀ j < N, Measurable (fun x => X x j))
    (c : Ω → ι) (hc' : ∀ j < N, Measurable (fun x => E (c x) j))
    {ε : ℝ} (hL : (L : ℝ) < ε * N)
    (herr : ∀ j < N, μ.real {x | E (c x) j ≠ X x j} ≤ ε) :
    ∃ j < N, μ.real {x | forecast E (X x) j ≠ X x j} < 8 * ε := by
  have hp := missed_mean (Y := fun x => forecast E (X x)) μ N hX
    (fun j hj => measurable_forecast E j (fun l hl => hX l (hl.trans hj)))
  have he := missed_mean (Y := fun x => E (c x)) μ N hX hc'
  have hl : (∫ x, (misses (forecast E (X x)) (X x) N : ℝ) ∂μ) ≤
      ∫ x, (4 : ℝ) * (L + (misses (E (c x)) (X x) N : ℝ)) ∂μ := by
    apply integral_mono hp.1 (((integrable_const (L : ℝ)).add he.1).const_mul (4 : ℝ))
    intro x
    simp only [Pi.add_apply]
    exact_mod_cast misses_bound E L hc (X x) N (c x)
  rw [hp.2, integral_const_mul, integral_add (integrable_const (L : ℝ)) he.1,
     integral_const, he.2, probReal_univ, one_smul] at hl
  by_contra! h
  have hb := sum_le_sum (s := range N) fun j hj => h j (mem_range.mp hj)
  have hu := sum_le_sum (s := range N) fun j hj => herr j (mem_range.mp hj)
  simp only [sum_const, card_range, nsmul_eq_mul] at hb hu
  linarith

end Szemeredi.Seeds
