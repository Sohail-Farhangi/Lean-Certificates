module

public import NilBohr.Interpolation
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compactness of normalized polynomial-curve families

The coefficient-space compactness assertion in Section 3.6 of
Alweiss--Farhangi, arXiv:2610.16605v4. A curve has a finite collection
of coordinates, each an ordinary polynomial of degree at most `D`.
The coordinates are represented by their coefficient arrays, so the
ambient space is an explicit finite-dimensional real vector space.
-/

@[expose] public section

noncomputable section

namespace NilBohr

open Polynomial

variable {ι : Type*} [Fintype ι]

/-- The scalar polynomial represented by a length-`D+1` coefficient vector. -/
def coefficientPolynomial (D : ℕ) (a : Fin (D + 1) → ℝ) : Polynomial ℝ := by
  classical
  exact Polynomial.ofFn (D + 1) a

/-- Evaluation of a polynomial curve with finitely many real coordinates. -/
def coefficientCurve (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => ∑ j : Fin (D + 1), a i j * t ^ (j : ℕ)

theorem coefficientPolynomial_natDegree_le (D : ℕ) (a : Fin (D + 1) → ℝ) :
    (coefficientPolynomial D a).natDegree ≤ D := by
  classical
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) a)

@[simp]
theorem coefficientPolynomial_coeff (D : ℕ) (a : Fin (D + 1) → ℝ) (j : Fin (D + 1)) :
    (coefficientPolynomial D a).coeff (j : ℕ) = a j := by
  classical
  exact Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt

theorem coefficientPolynomial_eval (D : ℕ) (a : Fin (D + 1) → ℝ) (t : ℝ) :
    (coefficientPolynomial D a).eval t = ∑ j : Fin (D + 1), a j * t ^ (j : ℕ) := by
  classical
  simp only [coefficientPolynomial, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial]

omit [Fintype ι] in
/-- Joint continuity in all polynomial coefficients and the real time. -/
theorem continuous_coefficientCurve (D : ℕ) :
    Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => coefficientCurve D z.1 z.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ =>
    ∑ j : Fin (D + 1), z.1 i j * z.2 ^ (j : ℕ))
  apply continuous_finsetSum
  intro j hj
  have hi : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hij : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => z.1 i j) :=
    (continuous_apply j).comp hi
  exact hij.mul (continuous_snd.pow (j : ℕ))

omit [Fintype ι] in
theorem continuous_coefficientCurve_at (D : ℕ) (t : ℝ) :
    Continuous (fun a : ι → Fin (D + 1) → ℝ => coefficientCurve D a t) :=
  (continuous_coefficientCurve (ι := ι) D).comp (continuous_id.prodMk continuous_const)

/-- The normalized family `K` from (3.16), in concrete coefficient coordinates. -/
def normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) : Set (ι → Fin (D + 1) → ℝ) :=
  {a | (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖coefficientCurve D a t‖ ≤ 1) ∧
    ‖coefficientCurve D a 1 - coefficientCurve D a 0‖ = ρ}

theorem isClosed_normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) :
    IsClosed (normalizedPolynomialCurves (ι := ι) D ρ) := by
  have hbound : IsClosed {a : ι → Fin (D + 1) → ℝ |
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖coefficientCurve D a t‖ ≤ 1} := by
    have hclosed : IsClosed (⋂ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
        {a : ι → Fin (D + 1) → ℝ | ‖coefficientCurve D a t‖ ≤ 1}) :=
      isClosed_iInter fun t => isClosed_iInter fun ht =>
        isClosed_le (continuous_coefficientCurve_at (ι := ι) D t).norm continuous_const
    simpa only [Set.ofPred_forall] using hclosed
  have hendpoint : IsClosed {a : ι → Fin (D + 1) → ℝ |
      ‖coefficientCurve D a 1 - coefficientCurve D a 0‖ = ρ} :=
    isClosed_eq ((continuous_coefficientCurve_at (ι := ι) D 1).sub
      (continuous_coefficientCurve_at (ι := ι) D 0)).norm continuous_const
  exact hbound.inter hendpoint

/-- The concrete normalized polynomial family is compact. This includes the
paper's matrix curves after indexing their off-diagonal coordinates by `ι`. -/
theorem isCompact_normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) :
    IsCompact (normalizedPolynomialCurves (ι := ι) D ρ) := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := exists_uniform_coeff_bound_on_unit_interval D
  apply (isCompact_closedBall (0 : ι → Fin (D + 1) → ℝ) C).of_isClosed_subset
    (isClosed_normalizedPolynomialCurves D ρ)
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hC.le).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hC.le).mpr
  intro j
  have hpbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(coefficientPolynomial D (a i)).eval t| ≤ (1 : ℝ) := by
    intro t ht
    rw [coefficientPolynomial_eval]
    have hi := norm_le_pi_norm (coefficientCurve D a t) i
    have hall := ha.1 t ht
    simpa only [coefficientCurve, Real.norm_eq_abs] using hi.trans hall
  have hh := hcoeff (coefficientPolynomial D (a i))
    (coefficientPolynomial_natDegree_le D (a i)) 1 hpbound (j : ℕ)
  simpa only [coefficientPolynomial_coeff, mul_one, Real.norm_eq_abs] using hh

end NilBohr
