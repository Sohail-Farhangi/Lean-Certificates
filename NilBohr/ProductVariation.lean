module

public import NilBohr.ProductSize

/-!
# Variation of the product size along polynomial curves

One cannot just add conclusions of nonconstancy on separate blocks.
For each fixed lattice translation, put the polynomials belonging to all
the blocks in a single sum of squares. Its top coefficient is positive.
-/

@[expose] public section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding MatrixPolynomialOscillation

variable {m : ℕ} {n : Fin m → ℕ}

abbrev Curves (n : Fin m → ℕ) := ∀ s, Matrix (Fin (n s)) (Fin (n s)) ℝ[X]

def curve (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) (t : ℝ) : G n :=
  fun s => ⟨evalMat (Q s) t, unitUpper_evalMat _ (hQ s) t⟩

theorem continuous_curve (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) :
    Continuous (curve Q hQ) := by
  apply continuous_pi
  intro s
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (Q s i j).continuous

def translated_entry (Q : Curves n) (C : Γ n) (p : Coordinate n) : ℝ[X] :=
  (Q p.1 * constantMatrix (C p.1).val) p.2.val.1 p.2.val.2

def translated_energy (Q : Curves n) (C : Γ n) : ℝ[X] :=
  ∑ p : Coordinate n, (translated_entry Q C p)^2

theorem eval_translated_energy (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) (C : Γ n)
    (t : ℝ) : (translated_energy Q C).eval t = energy (translate (curve Q hQ t) C) := by
  rw [energy_coordinates, translated_energy, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.eval_pow]
  change evalMat (Q p.1 * constantMatrix (C p.1).val) t p.2.val.1 p.2.val.2 ^ 2 =
    ((evalMat (Q p.1) t * (C p.1).val) p.2.val.1 p.2.val.2) ^ 2
  rw [evalMat_mul, evalMat_constantMatrix]

theorem translated_energy_positive_degree (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    {u v : ℝ} (huv : curve Q hQ u ≠ curve Q hQ v) (C : Γ n) :
    0 < (translated_energy Q C).natDegree := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp huv
  have hne : evalMat (Q s) u ≠ evalMat (Q s) v := fun he => hs (Subtype.ext he)
  obtain ⟨i, j, hij, hpos⟩ := exists_pos_natDegree_mul_constant
    (Q s) (hQ s) (C s).val (C s).property.1 u v hne
  exact natDegree_sum_squares_pos Finset.univ (translated_entry Q C)
    ⟨⟨s, ⟨(i,j), hij⟩⟩, Finset.mem_univ _, hpos⟩

/-- Lemma 3.4 for an arbitrary finite product of unitriangular groups.
The witnesses of nonconstancy can be outside the specified interval. -/
theorem size_varies (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    {u v : ℝ} (huv : curve Q hQ u ≠ curve Q hQ v) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, size (curve Q hQ s) ≠ size (curve Q hQ t) := by
  classical
  have hf := finite_minimizers _ (isCompact_Icc.image (continuous_curve Q hQ)
    : IsCompact (curve Q hQ '' Set.Icc a b))
  have hsel (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∃ C ∈ hf.toFinset, size (curve Q hQ t) = (translated_energy Q C).eval t := by
    obtain ⟨C,hC⟩ := exists_minimizer (curve Q hQ t)
    refine ⟨C, hf.mem_toFinset.mpr ⟨_, Set.mem_image_of_mem (curve Q hQ) ht, hC⟩, ?_⟩
    rw [eval_translated_energy Q hQ, hC]
  have hnon := finite_polynomial_selection_not_constant hf.toFinset (translated_energy Q)
    (fun C _ => translated_energy_positive_degree Q hQ huv C) a b hab
    (fun t => size (curve Q hQ t)) hsel
  by_contra! h
  exact hnon ⟨size (curve Q hQ a), fun t ht => h t ht a ⟨le_rfl, hab.le⟩⟩

end NilBohr.MatrixProduct
