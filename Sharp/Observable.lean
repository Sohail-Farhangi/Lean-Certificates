module

public import Sharp.Gram

/-! # Optimizing the integral of an observable -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {G : Type} [AddGroup G] {X : Type*} [MeasurableSpace X] {μ : Measure X}

def autoReal (S : Action G μ) (f : X → ℂ) (g : G) :=
  (∫ x, f (S.T g x) * conj (f x) ∂μ).re

theorem Action.integral (S : Action G μ) (g : G) (f : X → ℂ) :
    (∫ x, f (S.T g x) ∂μ) = ∫ x, f x ∂μ :=
  MeasurePreserving.integral_comp' (f := S.equiv g) (S.mp g) f

theorem autoReal_diff (S : Action G μ) (f : X → ℂ) (g h : G) :
    autoReal S f (g-h) = (∫ x, f (S.T g x) * conj (f (S.T h x)) ∂μ).re := by
  rw [autoReal, ← S.integral h (fun x => f (S.T (g-h) x) * conj (f x))]
  simp only [← S.add, sub_add_cancel]

variable [IsProbabilityMeasure μ]

theorem observable_dom (S : Action G μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (h1 : (∫ x, ‖f x‖^2 ∂μ) = 1) : Dominates (autoReal S f) (‖∫ x, f x ∂μ‖^2) := by
  constructor
  · simp only [autoReal,S.zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      integral_complex_ofReal,h1,Complex.ofReal_re]
  · intro g
    have h := autoReal_diff S f 0 g
    rw [zero_sub] at h
    rw [h,autoReal]
    have e (x : X) : f (S.T 0 x) * conj (f (S.T g x)) =
        conj (f (S.T g x) * conj (f x)) := by simp [S.zero,mul_comm]
    simp only [e, integral_conj, Complex.conj_re]
  intro I fi v a
  let Y := fun i x => f (S.T (v i) x)
  have hy (i) : MemLp (Y i) 2 μ := hf.comp_measurePreserving (S.mp _)
  simp_rw [autoReal_diff]
  rw [← integrated_gram a Y hy]
  apply le_trans _ (mean_sq (linComb_mem a Y hy))
  have e : (∫ x, linComb a Y x ∂μ) = ((∑ i, a i):ℝ) * (∫ x, f x ∂μ) := by
    unfold linComb
    rw [integral_finsetSum _ (fun i _ => ((hy i).const_mul (a i)).integrable (by norm_num))]
    simp only [Y,integral_const_mul,S.integral,Complex.ofReal_sum,sum_mul]
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

theorem observable_optimal [Countable G] {R : Set G} {s : ℝ} (hs : 2 < s)
    (hn : GroupNice R s) (S : Action G μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (h1 : (∫ x, ‖f x‖^2 ∂μ) = 1)
    (hz : ∀ r ∈ R, (∫ x, f (S.T r x) * conj (f x) ∂μ) = 0) :
    ‖∫ x, f x ∂μ‖ ≤ Real.sqrt (beta s) :=
  Real.le_sqrt_of_sq_le ((observable_dom S hf h1).optimal
    (fun r hr => by rw [autoReal, hz r hr, Complex.zero_re]) hs hn)

end Sharp
