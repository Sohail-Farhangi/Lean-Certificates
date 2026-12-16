module

public import NilBohr.MatrixOrbitColoring
public import NilBohr.FamilyEncoding
public import NilBohr.WeightCongruence
public import NilBohr.DecodingBridge
public import NilBohr.Consequences

/-!
# The uniform polychromatic approximation theorem

Theorem 1.9 is assembled here without a main-theorem hypothesis. A finite
family is encoded in one matrix, so a single omitted color controls every
expression. Constants are made uniform over all bounded matrix dimensions
before the family (and hence its coefficients) is chosen.
-/

@[expose] public section
noncomputable section

namespace NilBohr.MainTheorem

open Polynomial Matrix WeightedMatrices PolynomialRounding PrincipalIntervals
open MatrixOrbitColoring FamilyEncoding
open scoped BigOperators

/-- Theorem 1.9, with exactly the quantifier order recorded in Definitions. -/
theorem polychromaticApproximation : PolychromaticApproximation := by
  classical
  intro r m D hr hm hD
  let V := m * (D + 1)
  have hmatrix := fun n : Fin (V + 1) =>
    matrix_polynomial_orbit_coloring (n := n.val) V r (by omega : 1 ≤ r)
  choose B hB K hK hcolor using hmatrix
  let C : ℝ := 1 + ∑ n : Fin (V + 1), B n
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ n : Fin (V + 1), B n :=
      Finset.sum_nonneg (fun n _ => (hB n).le)
    dsimp [C]
    linarith
  have hBC : ∀ n, B n ≤ C := by
    intro n
    have hs := Finset.single_le_sum (s := Finset.univ) (f := B)
      (fun j _ => (hB j).le) (Finset.mem_univ n)
    dsimp [C]
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * C)
  let k₀ := 2 + T + ∑ n : Fin (V + 1), K n
  have hk₀ : 2 ≤ k₀ := by dsimp [k₀]; omega
  have hKbound : ∀ n, K n ≤ k₀ := by
    intro n
    have hs := Finset.single_le_sum (s := Finset.univ) (f := K)
      (fun j _ => Nat.zero_le (K j)) (Finset.mem_univ n)
    dsimp [k₀]
    omega
  refine ⟨C, hC, k₀, hk₀, ?_⟩
  intro P hP
  obtain ⟨N, hN, a, ha, habound, A, hA, hdA, hblocks⟩ := family_encoding m D P hP
  let n : Fin (V + 1) := ⟨N, by dsimp [V]; omega⟩
  have hweightsD : ∀ i j, i < j → a j - a i ≤ V := by
    intro i j hij
    exact (Nat.sub_le _ _).trans (habound j)
  obtain ⟨coloring, hcoloring⟩ := hcolor n a ha hweightsD A hA hdA
  refine ⟨coloring, ?_⟩
  intro α d k hα hd hk homit
  obtain ⟨γ, E, hγ, hiγ, hE, hprod, hbound⟩ :=
    hcoloring α d k hd ((hKbound n).trans hk) homit
  have hk2 : 2 ≤ k := hk₀.trans hk
  have hhalfsize : C / (1 / 2 : ℝ) < (k : ℝ) := by
    have hTk : T ≤ k := by dsimp [k₀] at hk; omega
    have hTkR : (T : ℝ) ≤ k := by exact_mod_cast hTk
    norm_num
    linarith
  have hboundC : ∀ i j, i < j → |E i j| ≤ C / (k : ℝ) ^ (a j - a i) := by
    intro i j hij
    exact (hbound i j hij).trans
      (div_le_div_of_nonneg_right (hBC n) (pow_nonneg (Nat.cast_nonneg k) _))
  have hsmall : ∀ i j, i < j → |E i j| < 1 / 2 := by
    intro i j hij
    have hw : 0 < a j - a i := Nat.sub_pos_of_lt (ha hij)
    exact (hboundC i j hij).trans_lt
      (polynomial_decay_lt hC (by norm_num) hk2 hw hhalfsize)
  intro v
  obtain ⟨b, hb, hblock, hweight⟩ := hblocks v
  let γ' := restrict b hb γ
  let E' := restrict b hb E
  have hγ' : UnitUpper γ' := unitUpper_restrict b hb γ hγ
  have hiγ' : IntegralMatrix γ' := integral_restrict b hb γ hiγ
  have hband : MatrixDecoding.band ((P v).monomialVector (d : ℝ)) * γ' = E' := by
    have heq := congrArg (restrict b hb) hprod
    rw [restrict_mul b hb _ γ
      (LeadingCoefficientControl.upper_dilate a _ _
        (LeadingCoefficientControl.upper_extract a A hA.1)) hγ.1] at heq
    rw [restrict_dilate_extract_eq b hb a (P v).cumulativeWeights hweight,
      hblock, (P v).dilate_extract_polynomialMatrix] at heq
    exact heq
  have hsmall' : ∀ i : Fin ((P v).extraDepth + 1),
      |E' i.castSucc (Fin.last ((P v).extraDepth + 1))| < 1 / 2 := by
    intro i
    apply hsmall
    exact inclusion_strictMono b hb (Fin.castSucc_lt_last i)
  rw [(P v).decoding_of_integral_correction (d : ℝ) γ' E' hγ' hiγ' hband hsmall']
  have htop : (0 : Fin ((P v).extraDepth + 2)) < Fin.last ((P v).extraDepth + 1) := by
    change 0 < (P v).extraDepth + 1
    omega
  have hbnd := hboundC (inclusion b hb 0)
    (inclusion b hb (Fin.last ((P v).extraDepth + 1)))
    (inclusion_strictMono b hb htop)
  rw [hweight, (P v).top_right_weight] at hbnd
  exact hbnd

end NilBohr.MainTheorem
