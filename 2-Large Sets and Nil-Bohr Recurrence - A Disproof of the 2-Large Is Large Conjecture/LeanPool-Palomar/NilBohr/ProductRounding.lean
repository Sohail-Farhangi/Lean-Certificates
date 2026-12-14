module

public import NilBohr.ProductSampling
public import NilBohr.PaperMatrix
public import NilBohr.PaperDilation

/-!
# Simultaneous box rounding for a finite product

All blocks use the same arithmetic progression. The centered half-open
box gives exactly the number of colors preceding (3.23), without endpoint bins.
-/

@[expose] public section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding WeightedMatrices CanonicalRepresentative
open BoundedStepRounding BoxProgression MatrixPolynomialOscillation

variable {m : ℕ} {n : Fin m → ℕ}

abbrev Weights (n : Fin m → ℕ) := ∀ s, Fin (n s) → ℕ

/-- Lemma 3.2, with a common width and possibly different lower
endpoints on all the strictly upper coordinates of all the blocks. -/
theorem rounding_of_common_box (a : Weights n) (ha : ∀ s, Monotone (a s)) (D M : ℕ)
    (hD : ∀ s i j, i < j → a s j - a s i ≤ D) (hM : D + 2 ≤ M)
    (A : Curves n) (hA : ∀ s, UnitUpper (A s)) (hdA : ∀ s, DegreeBound (a s) (A s))
    (lo : Coordinate n → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1)
    (hbox : ∀ s i j (hij : i < j), ∀ t : ℕ, t < M →
      PaperMatrix.rep (A s) (hA s) t i j ∈
        Set.Icc (lo ⟨s,⟨(i,j),hij⟩⟩) (lo ⟨s,⟨(i,j),hij⟩⟩ + ξ)) :
    ∃ C Q : Curves n,
      (∀ s, UnitUpper (C s)) ∧ (∀ s, UnitUpper (Q s)) ∧
      (∀ s, DegreeBound (a s) (C s)) ∧ (∀ s, DegreeBound (a s) (Q s)) ∧
      (∀ s, IntegerValued (C s)) ∧ (∀ s, A s * C s = Q s) ∧
      (∀ s, ∀ t : ℕ, t < M → evalMat (Q s) t = PaperMatrix.rep (A s) (hA s) t) ∧
      ∀ s i j, IsIntegralReal (((a s j - a s i).factorial : ℝ) *
        (C s i j).coeff (a s j - a s i)) := by
  let lower (s : Fin m) : Matrix (Fin (n s)) (Fin (n s)) ℝ :=
    fun i j => if h : i < j then lo ⟨s,⟨(i,j),h⟩⟩ else 0
  choose C Q hC hQ hdC hdQ hiC hprod hm hfac using fun s =>
    PaperMatrix.rounding_of_common_box (a s) (ha s) D M (hD s) hM (A s) (hA s) (hdA s)
      (lower s) ξ hξ hsmall (by
        intro i j hij t ht
        simpa only [lower, dite_eq_left hij] using hbox s i j hij t ht)
  exact ⟨C,Q,hC,hQ,hdC,hdQ,hiC,hprod,hm,hfac⟩

theorem rep_mem {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ[X])
    (hA : UnitUpper A) (t : ℝ) (i j : Fin d) (hij : i < j) :
    PaperMatrix.rep A hA t i j ∈ Set.Ico (-(1/2 : ℝ)) (1/2) := by
  have hb := canonicalRep_mem_box (evalMat A t) (fun _ _ => -(1/2 : ℝ))
    (unitUpper_evalMat A hA t) i j hij
  change -(1/2 : ℝ) ≤ PaperMatrix.rep A hA t i j ∧
    PaperMatrix.rep A hA t i j < -(1/2 : ℝ) + 1 at hb
  exact ⟨hb.1, by linarith [hb.2]⟩

theorem rep_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ[X]) (hA : UnitUpper A)
    (b q t : ℝ) : PaperMatrix.rep (affine A b q) (unitUpper_affine A hA b q) t =
    PaperMatrix.rep A hA (b + q * t) := by
  have hc (B C : Matrix (Fin d) (Fin d) ℝ) (hB : UnitUpper B) (hC : UnitUpper C)
      (he : B = C) : canonicalRep B (fun _ _ => -(1/2 : ℝ)) hB =
        canonicalRep C (fun _ _ => -(1/2 : ℝ)) hC := by subst C; rfl
  exact hc _ _ _ _ (evalMat_affine A b q t)

theorem card_boxes (n : Fin m → ℕ) (D : ℕ) :
    Fintype.card (Coordinate n → Fin (2 ^ (D + 3))) = 2 ^ ((D + 3) * ν n) := by
  classical
  rw [Fintype.card_fun, Fintype.card_fin, card_coordinate, pow_mul]

/-- A single small box along a bounded arithmetic progression of times. -/
theorem product_box (n : Fin m → ℕ) (P M : ℕ) (hP : 0 < P) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ R : ℕ → Coordinate n → ℝ,
      (∀ k i, R k i ∈ Set.Ico (-(1/2 : ℝ)) (1/2)) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∃ lo : Coordinate n → ℝ, ∀ k : ℕ, k < M → ∀ i,
          R (b + k * q) i ∈ Set.Icc (lo i) (lo i + 1 / (P : ℝ)) := by
  classical
  obtain ⟨W,hW,hmono⟩ := finite_vanDerWaerden (Coordinate n → Fin P) M (by omega)
  refine ⟨W,hW,?_⟩
  intro R hR
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  let color : ℕ → Coordinate n → Fin P := fun k i =>
    ⟨Nat.floor ((P : ℝ) * (R k i + 1/2)), by
      apply (Nat.floor_lt (mul_nonneg hPR.le (by linarith [(hR k i).1]))).mpr
      nlinarith [(hR k i).2]⟩
  obtain ⟨b,q,hq,hend,hconstant⟩ := hmono color
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨b,q,by omega,hq,by omega,hend,(fun i => ((color b i).val : ℝ) / P - 1/2),?_⟩
  intro k hk i
  have hindex := congrArg (fun f : Coordinate n → Fin P => (f i).val) (hconstant k hk)
  have hri := hR (b+k*q) i
  have hb := boxIndex_interval P hP (R (b+k*q) i) (abs_le.mpr ⟨hri.1,hri.2.le⟩)
  change R (b + k * q) i ∈ Set.Icc
    (((color (b + k * q) i).val : ℝ) / P - 1 / 2)
    (((color (b + k * q) i).val : ℝ) / P - 1 / 2 + 1 / P) at hb
  simpa only [hindex] using hb

end NilBohr.MatrixProduct
