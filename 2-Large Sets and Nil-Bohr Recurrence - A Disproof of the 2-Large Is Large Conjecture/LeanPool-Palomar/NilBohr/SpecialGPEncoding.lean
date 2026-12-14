module

public import NilBohr.MatrixDecoding
public import NilBohr.PolynomialRounding
public import Mathlib.Order.Fin.Basic

/-!
# Signed polynomial-matrix encoding of special generalized polynomials

The positive exponent vector supplies cumulative weights. The signed band
polynomial matrix then encodes the nested nearest-integer expression, with
top-right weight equal to its syntactic degree.
-/

@[expose] public section

noncomputable section

namespace NilBohr.SpecialGP

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding
open scoped BigOperators

def exponentVector : (P : SpecialGP) → Fin (P.extraDepth + 1) → ℕ
  | atom _ w _ => fun _ => w
  | nest _ w _ tail => Fin.cons w tail.exponentVector

def coefficientVector : (P : SpecialGP) → Fin (P.extraDepth + 1) → ℝ
  | atom a _ _ => fun _ => a
  | nest a _ _ tail => Fin.cons a tail.coefficientVector

theorem exponentVector_pos (P : SpecialGP) : ∀ i, 0 < P.exponentVector i := by
  induction P with
  | atom a w hw => intro i; exact hw
  | nest a w hw tail ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hw
    · exact ih j

theorem sum_exponentVector (P : SpecialGP) :
    ∑ i, P.exponentVector i = P.degree := by
  induction P with
  | atom a w hw =>
    change (∑ _i : Fin 1, w) = w
    simp
  | nest a w hw tail ih =>
    change (∑ i : Fin (tail.extraDepth + 2), Fin.cons w tail.exponentVector i) =
      w + tail.degree
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ih]

theorem depth_le_degree (P : SpecialGP) : P.extraDepth + 1 ≤ P.degree := by
  induction P with
  | atom a w hw => simp only [extraDepth, degree]; omega
  | nest a w hw tail ih => simp only [extraDepth, degree]; omega

theorem monomialVector_eq (P : SpecialGP) (t : ℝ) :
    P.monomialVector t = fun i => P.coefficientVector i * t ^ P.exponentVector i := by
  induction P with
  | atom a w hw => rfl
  | nest a w hw tail ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun ih j

end NilBohr.SpecialGP

namespace NilBohr.SpecialGPEncoding

/-- There are only finitely many possible dimensions and cumulative weight
vectors for expressions of degree at most `D`. Coefficients do not enter this
type, so taking a maximum over it preserves coefficient-uniform constants. -/
abbrev EncodingPattern (D : ℕ) :=
  Σ d : Fin (D + 1), Fin (d.val + 2) → Fin (D + 1)

instance (D : ℕ) : Finite (EncodingPattern D) := inferInstance

end NilBohr.SpecialGPEncoding

namespace NilBohr.SpecialGPEncoding

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding
open scoped BigOperators

variable {n : ℕ}

def cumulative (w : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  ∑ k : Fin n, if k.val < i.val then w k else 0

@[simp] theorem cumulative_zero (w : Fin n → ℕ) : cumulative w 0 = 0 := by
  simp [cumulative]

@[simp] theorem cumulative_last (w : Fin n → ℕ) : cumulative w (Fin.last n) = ∑ k, w k := by
  simp [cumulative]

theorem cumulative_succ (w : Fin n → ℕ) (i : Fin n) :
    cumulative w i.succ = cumulative w i.castSucc + w i := by
  have hterm : ∀ k : Fin n,
      (if k.val < i.succ.val then w k else 0) =
      (if k.val < i.castSucc.val then w k else 0) + (if k = i then w i else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp
    · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
      by_cases hlt : k.val < i.val
      · have hlt' : k.val < i.val + 1 := by omega
        simp [hlt, hlt', hki]
      · have hlt' : ¬ k.val < i.val + 1 := by omega
        simp [hlt, hlt', hki]
  simp only [cumulative, hterm, Finset.sum_add_distrib]
  simp

theorem cumulative_step (w : Fin n → ℕ) (i : Fin n) :
    cumulative w i.succ - cumulative w i.castSucc = w i := by
  rw [cumulative_succ]
  omega

theorem cumulative_strictMono (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    StrictMono (cumulative w) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [cumulative_succ]
  exact Nat.lt_add_of_pos_right (hw i)

theorem cumulative_weight_le_sum (w : Fin n → ℕ) (i j : Fin (n + 1)) :
    cumulative w j - cumulative w i ≤ ∑ k, w k := by
  apply (Nat.sub_le _ _).trans
  unfold cumulative
  apply Finset.sum_le_sum
  intro k hk
  split_ifs <;> omega

def polynomialEdge (c : Fin n → ℝ) (w : Fin n → ℕ) (i : Fin n) : ℝ[X] :=
  C (edge c i) * X ^ w i

def polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun k => (if j = k.castSucc then 1 else 0) +
      (if j = k.succ then polynomialEdge c w k else 0)) i

theorem edge_mul (c f : Fin n → ℝ) (i : Fin n) :
    edge (fun k => c k * f k) i = edge c i * f i := by
  unfold edge
  split_ifs <;> ring

theorem eval_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) (t : ℝ) :
    evalMat (polynomialBand c w) t = band (fun i => c i * t ^ w i) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [evalMat, polynomialBand, band, hj]
  · by_cases hjc : j = k.castSucc <;> by_cases hjs : j = k.succ <;>
      simp [evalMat, polynomialBand, band, polynomialEdge, edge_mul, hjc, hjs,
        ne_of_lt k.castSucc_lt_succ, ne_of_gt k.castSucc_lt_succ]

theorem polynomialBand_unitUpper (c : Fin n → ℝ) (w : Fin n → ℕ) :
    UnitUpper (polynomialBand c w) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hji
      simp [polynomialBand, ne_of_lt hji]
    · intro hji
      have hjs : j ≠ k.succ := ne_of_lt (hji.trans k.castSucc_lt_succ)
      simp [polynomialBand, ne_of_lt hji, hjs]
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [polynomialBand]
    · simp [polynomialBand, ne_of_lt k.castSucc_lt_succ]

theorem polynomialBand_degreeBound (c : Fin n → ℝ) (w : Fin n → ℕ) :
    DegreeBound (cumulative w) (polynomialBand c w) := by
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [polynomialBand, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [polynomialBand, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simpa [polynomialBand, hjc, cumulative_step, polynomialEdge] using
          Polynomial.natDegree_C_mul_X_pow_le (edge c k) (w k)
      · simp [polynomialBand, hjc, hjs]

theorem extract_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) :
    extract (cumulative w) (polynomialBand c w) = band c := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [extract, polynomialBand, band, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [extract, polynomialBand, band, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simp [extract, polynomialBand, band, hjc, polynomialEdge, cumulative_step]
      · simp [extract, polynomialBand, band, hjc, hjs]

theorem dilate_band (c : Fin n → ℝ) (w : Fin n → ℕ) (t : ℝ) :
    dilate (cumulative w) t (band c) = band (fun i => c i * t ^ w i) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [dilate, band, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [dilate, band, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simp [dilate, band, hjc, cumulative_step, edge_mul, mul_comm]
      · simp [dilate, band, hjc, hjs]

theorem extract_affine_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ)
    (b q : ℝ) (hq : q ≠ 0) :
    extract (cumulative w) (affine (polynomialBand c w) b q) =
      band (fun i => c i * q ^ w i) := by
  rw [extract_affine _ _ (polynomialBand_degreeBound c w) b q hq,
    extract_polynomialBand, dilate_band]

end NilBohr.SpecialGPEncoding

namespace NilBohr.SpecialGP

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding SpecialGPEncoding

def cumulativeWeights (P : SpecialGP) : Fin (P.extraDepth + 2) → ℕ :=
  cumulative P.exponentVector

def polynomialMatrix (P : SpecialGP) :
    Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ[X] :=
  polynomialBand P.coefficientVector P.exponentVector

theorem cumulativeWeights_strictMono (P : SpecialGP) : StrictMono P.cumulativeWeights :=
  cumulative_strictMono P.exponentVector P.exponentVector_pos

@[simp] theorem cumulativeWeights_zero (P : SpecialGP) : P.cumulativeWeights 0 = 0 :=
  cumulative_zero _

@[simp] theorem cumulativeWeights_last (P : SpecialGP) :
    P.cumulativeWeights (Fin.last (P.extraDepth + 1)) = P.degree := by
  rw [cumulativeWeights, cumulative_last, sum_exponentVector]

theorem weight_le_degree (P : SpecialGP) (i j : Fin (P.extraDepth + 2)) :
    P.cumulativeWeights j - P.cumulativeWeights i ≤ P.degree := by
  simpa only [cumulativeWeights, sum_exponentVector] using
    cumulative_weight_le_sum P.exponentVector i j

theorem cumulativeWeights_le_degree (P : SpecialGP) (i : Fin (P.extraDepth + 2)) :
    P.cumulativeWeights i ≤ P.degree := by
  simpa only [cumulativeWeights_zero, Nat.sub_zero] using P.weight_le_degree 0 i

@[simp] theorem top_right_weight (P : SpecialGP) :
    P.cumulativeWeights (Fin.last (P.extraDepth + 1)) - P.cumulativeWeights 0 = P.degree := by
  simp

theorem polynomialMatrix_unitUpper (P : SpecialGP) : UnitUpper P.polynomialMatrix :=
  polynomialBand_unitUpper _ _

theorem polynomialMatrix_degreeBound (P : SpecialGP) :
    DegreeBound P.cumulativeWeights P.polynomialMatrix := polynomialBand_degreeBound _ _

theorem eval_polynomialMatrix (P : SpecialGP) (t : ℝ) :
    evalMat P.polynomialMatrix t = band (P.monomialVector t) := by
  rw [polynomialMatrix, eval_polynomialBand, P.monomialVector_eq]

theorem dilate_extract_polynomialMatrix (P : SpecialGP) (t : ℝ) :
    dilate P.cumulativeWeights t (extract P.cumulativeWeights P.polynomialMatrix) =
      band (P.monomialVector t) := by
  rw [polynomialMatrix, cumulativeWeights, extract_polynomialBand, dilate_band,
    P.monomialVector_eq]

theorem extract_affine_polynomialMatrix (P : SpecialGP) (b q : ℝ) (hq : q ≠ 0) :
    extract P.cumulativeWeights (affine P.polynomialMatrix b q) =
      band (P.monomialVector q) := by
  rw [polynomialMatrix, cumulativeWeights, extract_affine_polynomialBand _ _ b q hq,
    P.monomialVector_eq]

/-- The weighted extraction of the encoded polynomial at an affine step
decodes the original nested expression at that step. -/
theorem decoding_extracted_polynomialMatrix (P : SpecialGP) (b q : ℝ) (hq : q ≠ 0)
    (γ : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℤ)
    (E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hdiag : γ (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1)
    (hprod : extract P.cumulativeWeights (affine P.polynomialMatrix b q) * realMatrix γ = E)
    (hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
        E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2) :
    integerDistance (P.eval q) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  rw [P.extract_affine_polynomialMatrix b q hq] at hprod
  exact (P.matrix_decoding q γ E hdiag hprod hcenter).2

def encodingPattern (P : SpecialGP) (D : ℕ) (hP : P.degree ≤ D) :
    SpecialGPEncoding.EncodingPattern D :=
  ⟨⟨P.extraDepth, by have := P.depth_le_degree; omega⟩,
    fun i => ⟨P.cumulativeWeights i, by have := P.cumulativeWeights_le_degree i; omega⟩⟩

theorem encodingPattern_strictMono (P : SpecialGP) (D : ℕ) (hP : P.degree ≤ D) :
    StrictMono (P.encodingPattern D hP).2 := by
  intro i j hij
  exact P.cumulativeWeights_strictMono hij

end NilBohr.SpecialGP
