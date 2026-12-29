module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mixing.FMZChacon
public import Mixing.FMZDisintegration
public import Mixing.FMZRepresentations

@[expose] public section

/-! ## Mixing.ChaconKoopmanHeightLimits -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # The weak operator polynomial limits along the Chacon heights -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- The powers of the Chacon map along multiples of the cutting-and-stacking heights. -/
def chaconHeightTime (m n : ℕ) : Multiplicative ℤ :=
  Multiplicative.ofAdd (↑(m*chaconTowerHeight n) : ℤ)

/-- The polynomial in the inverse Koopman operator, with coefficients given by
the law of the number of crossed spacers. -/
noncomputable def chaconHeightPolynomialOperator (m : ℕ) :
    Lp ℂ 2 chaconTowerSystem.measure →L[ℂ] Lp ℂ 2 chaconTowerSystem.measure :=
  ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
    (chaconTowerSystem.koopmanRep (Multiplicative.ofAdd (-(k : ℤ))) : _ →L[ℂ] _)

private theorem chaconHeight_coeff_bounded (g : Multiplicative ℤ)
    (X Y : BoundedObservable (ChaconOdometer × Bool)) :
    inner ℂ (X.l2 chaconTowerSystem.measure)
        (chaconTowerSystem.koopmanRep g (Y.l2 chaconTowerSystem.measure)) =
      ∫ x, X.conjugate x * Y (chaconTowerSystem.act g x) ∂chaconTowerSystem.measure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [X.coe_l2 chaconTowerSystem.measure, chaconTowerSystem.koopman_ae_observable g Y] with x hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply', BoundedObservable.conjugate_apply, System.translated_apply]

private theorem tendsto_chaconHeight_coeff_bounded (m : ℕ)
    (X Y : BoundedObservable (ChaconOdometer × Bool)) :
    Tendsto (fun n : ℕ ↦ inner ℂ (X.l2 chaconTowerSystem.measure)
      (chaconTowerSystem.koopmanRep (chaconHeightTime m n)
        (Y.l2 chaconTowerSystem.measure))) atTop
      (𝓝 (inner ℂ (X.l2 chaconTowerSystem.measure)
        (chaconHeightPolynomialOperator m (Y.l2 chaconTowerSystem.measure)))) := by
  have h := tendsto_chaconTower_polynomial_correlations m Y.measurable X.conjugate.measurable
    X.conjugate.bound_nonneg Y.norm_le X.conjugate.norm_le
  have hcoer (g : Multiplicative ℤ) :
      ((chaconTowerSystem.koopmanRep g : _ →L[ℂ] _) (Y.l2 chaconTowerSystem.measure)) =
        chaconTowerSystem.koopmanRep g (Y.l2 chaconTowerSystem.measure) := rfl
  simp only [chaconHeightPolynomialOperator, sum_apply, smul_apply, inner_sum,
    inner_smul_right_eq_smul, hcoer, chaconHeight_coeff_bounded, chaconHeightTime]
  exact h

/-- Every ultrafilter refining the sequence of tower heights gives the
polynomial limit on the entire Chacon L² space. -/
theorem ultrafilterOperator_chaconHeight (m : ℕ) (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
    ultrafilterOperator chaconTowerSystem.koopmanRep (p.map (chaconHeightTime m)) =
      chaconHeightPolynomialOperator m := by
  let L := ultrafilterOperator chaconTowerSystem.koopmanRep (p.map (chaconHeightTime m))
  let Q := chaconHeightPolynomialOperator m
  have hT : Tendsto (chaconHeightTime m) (p : Filter ℕ) ((p.map (chaconHeightTime m) : Ultrafilter _) : Filter _) :=
    le_rfl
  have hBound (X Y : BoundedObservable (ChaconOdometer × Bool)) :
      inner ℂ (X.l2 chaconTowerSystem.measure) (L (Y.l2 chaconTowerSystem.measure)) =
        inner ℂ (X.l2 chaconTowerSystem.measure) (Q (Y.l2 chaconTowerSystem.measure)) := by
    have hL := (tendsto_ultrafilterOperator_coeff chaconTowerSystem.koopmanRep
      (p.map (chaconHeightTime m)) (X.l2 chaconTowerSystem.measure) (Y.l2 chaconTowerSystem.measure)).comp hT
    exact tendsto_nhds_unique hL ((tendsto_chaconHeight_coeff_bounded m X Y).mono_left hp)
  apply ContinuousLinearMap.ext
  intro y
  apply (ext_iff_inner_left ℂ).2
  intro x
  refine (BoundedObservable.denseRange_l2 chaconTowerSystem.measure).induction_on₂ ?_ hBound x y
  exact isClosed_eq (continuous_fst.inner (L.continuous.comp continuous_snd))
    (continuous_fst.inner (Q.continuous.comp continuous_snd))

/-- Janvresse–Prikhod’ko–de la Rue–Ryzhikov, Theorem 2.2, for the concrete
odometer tower, expressed as convergence of every weak operator coefficient. -/
theorem tendsto_chaconHeight_koopman_coeff (m : ℕ)
    (v w : Lp ℂ 2 chaconTowerSystem.measure) :
    Tendsto (fun n ↦ inner ℂ v (chaconTowerSystem.koopmanRep (chaconHeightTime m n) w)) atTop
      (𝓝 (inner ℂ v (chaconHeightPolynomialOperator m w))) := by
  rw [tendsto_iff_ultrafilter]
  intro p hp
  have hT : Tendsto (chaconHeightTime m) (p : Filter ℕ) ((p.map (chaconHeightTime m) : Ultrafilter _) : Filter _) :=
    le_rfl
  have h := (tendsto_ultrafilterOperator_coeff chaconTowerSystem.koopmanRep
    (p.map (chaconHeightTime m)) v w).comp hT
  change Tendsto (fun n ↦ inner ℂ v (chaconTowerSystem.koopmanRep (chaconHeightTime m n) w)) _
    (𝓝 (inner ℂ v (ultrafilterOperator chaconTowerSystem.koopmanRep
      (p.map (chaconHeightTime m)) w))) at h
  rwa [ultrafilterOperator_chaconHeight m p hp] at h

end Mixing
end

/-! ## Mixing.PolynomialLimits -/

section

namespace Mixing

open Polynomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The polynomial step in Example 2. If the generator has no eigenvectors,
then every nonzero polynomial in it is injective. -/
theorem aeval_injective_of_no_eigenvectors (A : H →L[ℂ] H)
    (hA : ∀ z : ℂ, Function.Injective (A - algebraMap ℂ (H →L[ℂ] H) z))
    {Q : ℂ[X]} (hQ : Q ≠ 0) : Function.Injective (aeval A Q) := by
  have hmul (B C : H →L[ℂ] H) (hB : Function.Injective B) (hC : Function.Injective C) :
      Function.Injective (B * C) := by
    intro x y he
    exact hC (hB he)
  have hroots (s : Multiset ℂ) :
      Function.Injective (aeval A (s.map (fun a ↦ X - C a)).prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, map_one]
      exact fun _ _ he ↦ he
    | cons a s hs =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul]
      apply hmul _ _ _ hs
      simpa only [map_sub, aeval_X, aeval_C] using hA a
  have hlead : Function.Injective (algebraMap ℂ (H →L[ℂ] H) Q.leadingCoeff) :=
    smul_right_injective H (leadingCoeff_ne_zero.mpr hQ)
  rw [(IsAlgClosed.splits Q).eq_prod_roots, map_mul, aeval_C]
  exact hmul _ _ hlead (hroots Q.roots)

/-- The spectral conclusion of the polynomial case of Example 2, conditional on
the polynomial form of the weak limit supplied by the Chacon classification. -/
theorem example2_spectrallyDisjoint_of_polynomial_limit
    [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (U : Multiplicative ℤ →* (H ≃ₗᵢ[ℂ] H))
    (V : Multiplicative ℤ →* (K ≃ₗᵢ[ℂ] K)) (p : Ultrafilter (Multiplicative ℤ))
    (hA : ∀ z : ℂ,
      Function.Injective ((U (Multiplicative.ofAdd 1) : H →L[ℂ] H) -
        algebraMap ℂ (H →L[ℂ] H) z))
    {Q : ℂ[X]} (hQ : Q ≠ 0)
    (hlim : ultrafilterOperator U p = aeval (U (Multiplicative.ofAdd 1) : H →L[ℂ] H) Q)
    (hmix : ultrafilterOperator V p = 0) : SpectrallyDisjoint U V := by
  apply spectrallyDisjoint_of_ultrafilterOperator_injective U V p _ hmix
  rw [hlim]
  exact aeval_injective_of_no_eigenvectors _ hA hQ

end Mixing
end

/-! ## Mixing.ChaconPolynomialApplication -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/






/-! # Example 2, applied to the concrete Chacon tower -/

section

open MeasureTheory Filter Set Polynomial
open scoped Classical Topology InnerProductSpace

namespace Mixing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem power_eigenvector (E : H ≃ₗᵢ[ℂ] H) (v : H) (z : ℂ) (h : E v = z • v) :
    ∀ n : ℕ, (E^n) v = z^n • v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change E ((E^n) v) = _
    rw [ih, map_smul, h, smul_smul, pow_succ]

/-- Weak mixing of an integer action rules out eigenvectors of its generator. -/
theorem generator_sub_scalar_injective_of_weaklyMixing
    (U : Multiplicative ℤ →* (H ≃ₗᵢ[ℂ] H)) (hWeak : IsWeaklyMixing U) (z : ℂ) :
    Function.Injective ((U (Multiplicative.ofAdd 1) : H →L[ℂ] H) -
      algebraMap ℂ (H →L[ℂ] H) z) := by
  let : Countable (Multiplicative ℤ) := by change Countable ℤ; infer_instance
  let r := Multiplicative.ofAdd (1 : ℤ)
  let E := U r
  let A : H →L[ℂ] H := (E : H →L[ℂ] H) - algebraMap ℂ (H →L[ℂ] H) z
  intro x y hxy
  let v := x - y
  have hvA : A v = 0 := by
    change A (x-y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  have hvE : E v = z • v := sub_eq_zero.mp hvA
  by_contra hne
  have hvne : v ≠ 0 := sub_ne_zero.mpr hne
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hz : ‖z‖ = 1 := by
    have h := congrArg norm hvE
    rw [E.norm_map, norm_smul] at h
    exact mul_right_cancel₀ hvpos.ne' (by simpa only [one_mul] using h.symm)
  have hnz : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hvInv : E⁻¹ v = z⁻¹ • v := by
    apply E.injective
    change E (E.symm v) = E (z⁻¹ • v)
    rw [E.apply_symm_apply, map_smul, hvE, smul_smul, inv_mul_cancel₀ hnz, one_smul]
  have hg (g : Multiplicative ℤ) : U g v = z^g.toAdd • v := by
    have he : r ^ g.toAdd = g := by
      change g.toAdd • (1 : ℤ) = g.toAdd
      simp
    have hg (n : ℤ) : (E^n) v = z^n • v := by
      cases n with
      | ofNat n =>
        simpa only [Int.ofNat_eq_natCast, zpow_natCast] using power_eigenvector E v z hvE n
      | negSucc n =>
        have hn : (Int.negSucc n : ℤ) = -((n+1 : ℕ) : ℤ) := by omega
        rw [hn, zpow_neg, zpow_natCast, ← inv_pow, zpow_neg, zpow_natCast, ← inv_pow]
        exact power_eigenvector E⁻¹ v z⁻¹ hvInv _
    calc
      U g v = U (r ^ g.toAdd) v := congrArg (fun t ↦ U t v) he.symm
      _ = (E ^ g.toAdd) v := by rw [map_zpow]
      _ = z^g.toAdd • v := hg _
  have hcoeff (g : Multiplicative ℤ) : ‖⟪v, U g v⟫_ℂ‖ = ‖v‖^2 := by
    rw [hg, inner_smul_right, norm_mul, norm_zpow, hz, one_zpow, one_mul,
      inner_self_eq_norm_sq_to_K]
    rw [norm_pow]
    change ‖((‖v‖ : ℝ) : ℂ)‖ ^ 2 = ‖v‖ ^ 2
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
  obtain ⟨F, hF⟩ := exists_isFolnerSequence (G := Multiplicative ℤ)
  have havg := hWeak v F hF
  have hconst (n : ℕ) : (∑ g ∈ F n, ‖⟪v, U g v⟫_ℂ‖) / (F n).card = ‖v‖^2 := by
    simp only [hcoeff, Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (hF.1 n).card_ne_zero)
  simp_rw [hconst] at havg
  have hzero := tendsto_nhds_unique havg tendsto_const_nhds
  exact (pow_ne_zero _ hvpos.ne') hzero.symm

/-- The weak-limit classification stated in Example 2, restricted to the
mean-zero space and with Laurent monomials factored off. This is the cited
classification input, rather than a theorem of this module. -/
def HasChaconPolynomialLimits : Prop :=
  let U := chaconTowerSystem.koopmanZeroRep
  ∀ p : Ultrafilter (Multiplicative ℤ), p ∈ freeUltrafilters (Multiplicative ℤ) →
    ultrafilterOperator U p = 0 ∨
      ∃ (b : ℤ) (Q : ℂ[X]), Q ≠ 0 ∧ ultrafilterOperator U p =
        (U (Multiplicative.ofAdd b) : _ →L[ℂ] _) *
          aeval (U (Multiplicative.ofAdd 1) : _ →L[ℂ] _) Q

/-- The mixing-or-generation conclusion of Example 2 for the concrete tower.
Only the weak-limit classification is supplied as an input. -/
theorem example2_chaconTower_of_polynomial_classification
    (hClass : HasChaconPolynomialLimits) (p : Ultrafilter (Multiplicative ℤ))
    (hp : p ∈ freeUltrafilters (Multiplicative ℤ)) :
    chaconTowerSystem.IsUMixing {p} ∨
      (chaconTowerSystem.generatedSigma {p} = (inferInstance : MeasurableSpace (ChaconOdometer × Bool)) ∧
        ∀ {Y : Type*} [MeasurableSpace Y] (T : System (Multiplicative ℤ) Y), T.IsUMixing {p} →
          SpectrallyDisjoint chaconTowerSystem.koopmanZeroRep T.koopmanZeroRep) := by
  let U := chaconTowerSystem.koopmanZeroRep
  rcases hClass p hp with h | ⟨b, Q, hQ, hlim⟩
  · left
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact h
  · right
    have hinj : Function.Injective (ultrafilterOperator U p) := by
      rw [hlim]
      exact (U (Multiplicative.ofAdd b)).injective.comp
        (aeval_injective_of_no_eigenvectors _ (generator_sub_scalar_injective_of_weaklyMixing U
          chaconTower_isWeaklyMixing) hQ)
    exact chaconTowerSystem.generated_and_spectrallyDisjoint_of_injective_limit p hinj

end Mixing
end

/-! ## Mixing.ChaconHeightConsequences -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/





/-! # A concrete free ultrafilter for the polynomial case of Example 2 -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- The polynomial variable records the integer spacer count. -/
theorem chaconPolynomial_coeff (m k : ℕ) (hk : k ≤ m) :
    (chaconPolynomial m).coeff k = chaconSpacerProbability m k := by
  simp only [chaconPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), ite_true, chaconSpacerProbability]

theorem chaconSpacerProbability_one_zero : chaconSpacerProbability 1 0 = 1/2 := by
  rw [← chaconPolynomial_coeff 1 0 (by decide), chaconPolynomial_one, Polynomial.coeff_C_mul]
  norm_num

theorem chaconSpacerProbability_one_one : chaconSpacerProbability 1 1 = 1/2 := by
  rw [← chaconPolynomial_coeff 1 1 (by decide), chaconPolynomial_one, Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
  norm_num

/-- The polynomial height limit restricted to the mean-zero Koopman subspace. -/
noncomputable def chaconHeightPolynomialOperatorZero (m : ℕ) :
    meanZero chaconTowerSystem.measure →L[ℂ] meanZero chaconTowerSystem.measure :=
  ∑ k ∈ Finset.range (m+1), chaconSpacerProbability m k •
    (chaconTowerSystem.koopmanZeroRep (Multiplicative.ofAdd (-(k : ℤ))) : _ →L[ℂ] _)

theorem ultrafilterOperator_chaconHeight_zero (m : ℕ) (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
    ultrafilterOperator chaconTowerSystem.koopmanZeroRep (p.map (chaconHeightTime m)) =
      chaconHeightPolynomialOperatorZero m := by
  let S := chaconTowerSystem
  let V := (meanZero S.measure).subtypeL
  have hsub : Intertwines S.koopmanZeroRep S.koopmanRep V := fun _ _ ↦ rfl
  apply ContinuousLinearMap.ext
  intro w
  apply Subtype.ext
  change V (ultrafilterOperator S.koopmanZeroRep (p.map (chaconHeightTime m)) w) =
    V (chaconHeightPolynomialOperatorZero m w)
  rw [hsub.ultrafilter, ultrafilterOperator_chaconHeight m p hp]
  simp only [chaconHeightPolynomialOperator, chaconHeightPolynomialOperatorZero, sum_apply,
    smul_apply, map_sum, ContinuousLinearMap.map_smul_of_tower]
  rfl

private theorem injective_chaconHeightPolynomialOperatorZero_one :
    Function.Injective (chaconHeightPolynomialOperatorZero 1) := by
  let U := chaconTowerSystem.koopmanZeroRep
  have hGen := generator_sub_scalar_injective_of_weaklyMixing U chaconTower_isWeaklyMixing (-1)
  have hVal (v : meanZero chaconTowerSystem.measure) :
      chaconHeightPolynomialOperatorZero 1 v =
        (1/2 : ℝ) • (v + U (Multiplicative.ofAdd (-1)) v) := by
    simp only [chaconHeightPolynomialOperatorZero, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, add_apply, smul_apply, chaconSpacerProbability_one_zero, chaconSpacerProbability_one_one,
      Nat.cast_zero, Nat.cast_one, neg_zero, show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl,
      map_one, smul_add, U]
    rfl
  have hmul (v : meanZero chaconTowerSystem.measure) :
      U (Multiplicative.ofAdd 1) (U (Multiplicative.ofAdd (-1)) v) = v := by
    change (U (Multiplicative.ofAdd 1) * U (Multiplicative.ofAdd (-1))) v = _
    rw [← map_mul, show Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1) = 1 by rfl,
      map_one]
    rfl
  intro v w h
  rw [hVal, hVal] at h
  have hh := congrArg (fun z : meanZero chaconTowerSystem.measure ↦ (2 : ℝ) • z) h
  simp only [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul] at hh
  have he := congrArg (U (Multiplicative.ofAdd 1)) hh
  rw [map_add, map_add, hmul, hmul] at he
  apply hGen
  simp only [sub_apply, ContinuousLinearMap.algebraMap_apply, neg_smul, one_smul, sub_neg_eq_add]
  exact he

private theorem injective_chaconHeightTime_one : Function.Injective (chaconHeightTime 1) := by
  have ht : StrictMono chaconTowerHeight := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [chaconTowerHeight]
    omega
  intro n k h
  apply ht.injective
  have he := congrArg Multiplicative.toAdd h
  change (↑(1 * chaconTowerHeight n) : ℤ) = ↑(1 * chaconTowerHeight k) at he
  simp only [one_mul] at he
  exact Int.ofNat_inj.mp he

/-- The height sequence for `m = 1` realizes an injective free-ultrafilter
limit of the concrete Chacon system. -/
theorem chaconTower_exists_free_injective_limit :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ),
      Function.Injective (ultrafilterOperator chaconTowerSystem.koopmanZeroRep p) := by
  let q : Ultrafilter ℕ := Ultrafilter.of atTop
  let p := q.map (chaconHeightTime 1)
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨p, ?_, ?_⟩
  · change (p : Filter (Multiplicative ℤ)) ≤ cofinite
    refine (Filter.map_mono hq).trans ?_
    change Tendsto (chaconHeightTime 1) atTop cofinite
    simpa only [Nat.cofinite_eq_atTop] using injective_chaconHeightTime_one.tendsto_cofinite
  · rw [show p = q.map (chaconHeightTime 1) by rfl, ultrafilterOperator_chaconHeight_zero 1 q hq]
    exact injective_chaconHeightPolynomialOperatorZero_one

/-- Example 2's generation and spectral-disjointness conclusion is attained
along a specific free ultrafilter of the actual Chacon system. -/
theorem example2_chaconTower_height_ultrafilter :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ),
      chaconTowerSystem.generatedSigma {p} = (inferInstance : MeasurableSpace (ChaconOdometer × Bool)) ∧
      ∀ {Y : Type*} [MeasurableSpace Y] (T : System (Multiplicative ℤ) Y), T.IsUMixing {p} →
        SpectrallyDisjoint chaconTowerSystem.koopmanZeroRep T.koopmanZeroRep := by
  obtain ⟨p, hp, hinj⟩ := chaconTower_exists_free_injective_limit
  exact ⟨p, hp, chaconTowerSystem.generated_and_spectrallyDisjoint_of_injective_limit p hinj⟩

/-- Chacon's system is spectrally disjoint from every strongly mixing system. -/
theorem example2_chaconTower_spectrallyDisjoint_stronglyMixing
    {Y : Type*} [MeasurableSpace Y] (T : System (Multiplicative ℤ) Y)
    (hT : IsStronglyMixing T.koopmanZeroRep) :
    SpectrallyDisjoint chaconTowerSystem.koopmanZeroRep T.koopmanZeroRep := by
  obtain ⟨p, hp, _, hdis⟩ := example2_chaconTower_height_ultrafilter
  have hm := (isStronglyMixing_iff_isUMixing_free T.koopmanZeroRep).mp hT
  exact hdis T (fun q hq ↦ hm q (Set.mem_singleton_iff.mp hq ▸ hp))

end Mixing
end

/-! ## Mixing.ChaconAllHeightLimits -/

/-
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sohail Farhangi
-/




/-! # Injectivity at every positive multiple of a Chacon tower height -/

section

open MeasureTheory Filter Set
open scoped Classical ENNReal Topology

namespace Mixing

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : IsProbabilityMeasure chaconTowerSystem.measure := chaconTowerSystem.probability

/-- The inverse Koopman generator on the mean-zero subspace. -/
noncomputable def chaconInverseGeneratorZero :
    meanZero chaconTowerSystem.measure →L[ℂ] meanZero chaconTowerSystem.measure :=
  chaconTowerSystem.koopmanZeroRep (Multiplicative.ofAdd (-1))

private theorem chaconInverseGeneratorZero_pow (k : ℕ) :
    chaconInverseGeneratorZero^k =
      (chaconTowerSystem.koopmanZeroRep (Multiplicative.ofAdd (-(k : ℤ))) : _ →L[ℂ] _) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, neg_zero, show Multiplicative.ofAdd (0 : ℤ) = 1 by rfl,
      map_one]
    rfl
  | succ k hk =>
    rw [pow_succ, hk, chaconInverseGeneratorZero, Nat.cast_succ, neg_add,
      show Multiplicative.ofAdd (-(k : ℤ) + -1) =
        Multiplicative.ofAdd (-(k : ℤ)) * Multiplicative.ofAdd (-1) by rfl, map_mul]
    rfl

theorem chaconHeightPolynomialOperatorZero_eq_aeval (m : ℕ) :
    chaconHeightPolynomialOperatorZero m =
      Polynomial.aeval chaconInverseGeneratorZero ((chaconPolynomial m).map (algebraMap ℝ ℂ)) := by
  simp only [chaconHeightPolynomialOperatorZero, chaconPolynomial, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_sum, map_mul,
    map_pow, Polynomial.aeval_C, Polynomial.aeval_X, chaconInverseGeneratorZero_pow,
    chaconSpacerProbability]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply, mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply,
    IsScalarTower.algebraMap_smul ℂ]

private theorem chaconInverseGeneratorZero_sub_scalar_injective (z : ℂ) :
    Function.Injective (fun v : meanZero chaconTowerSystem.measure ↦
      chaconInverseGeneratorZero v - z • v) := by
  let U := chaconTowerSystem.koopmanZeroRep
  have hinv (v : meanZero chaconTowerSystem.measure) :
      U (Multiplicative.ofAdd 1) (U (Multiplicative.ofAdd (-1)) v) = v := by
    change (U (Multiplicative.ofAdd 1) * U (Multiplicative.ofAdd (-1))) v = _
    rw [← map_mul, show Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1) = 1 by rfl, map_one]
    rfl
  intro v w h
  change U (Multiplicative.ofAdd (-1)) v - z • v = U (Multiplicative.ofAdd (-1)) w - z • w at h
  by_cases hz : z = 0
  · simp only [hz, zero_smul, sub_zero] at h
    exact (U (Multiplicative.ofAdd (-1))).injective h
  · have hv := congrArg (U (Multiplicative.ofAdd 1)) h
    simp only [map_sub, map_smul, hinv] at hv
    have hw := congrArg (fun x : meanZero chaconTowerSystem.measure ↦ (-z⁻¹) • x) hv
    simp only [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hz, neg_smul, one_smul,
      sub_neg_eq_add] at hw
    apply generator_sub_scalar_injective_of_weaklyMixing U chaconTower_isWeaklyMixing z⁻¹
    change U (Multiplicative.ofAdd 1) v - z⁻¹ • v = U (Multiplicative.ofAdd 1) w - z⁻¹ • w
    simpa only [sub_eq_add_neg, add_comm] using hw

/-- All the height-multiple limit polynomials are injective on mean-zero L². -/
theorem chaconHeightPolynomialOperatorZero_injective (m : ℕ) :
    Function.Injective (chaconHeightPolynomialOperatorZero m) := by
  rw [chaconHeightPolynomialOperatorZero_eq_aeval]
  refine aeval_injective_of_no_eigenvectors _ (fun z ↦ ?_) ?_
  · exact chaconInverseGeneratorZero_sub_scalar_injective z
  intro h
  have hm := (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h
  exact chaconPolynomial_ne_zero m hm

/-- Positive multiples of the tower heights escape every finite subset of the group. -/
theorem tendsto_chaconHeightTime_cofinite (m : ℕ) (hm : 0 < m) :
    Tendsto (chaconHeightTime m) atTop cofinite := by
  have ht : StrictMono chaconTowerHeight := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [chaconTowerHeight]
    omega
  have hInj : Function.Injective (chaconHeightTime m) := by
    intro n k h
    apply ht.injective
    have he := congrArg Multiplicative.toAdd h
    change (↑(m * chaconTowerHeight n) : ℤ) = ↑(m * chaconTowerHeight k) at he
    exact Nat.eq_of_mul_eq_mul_left hm (Int.ofNat_inj.mp he)
  simpa only [Nat.cofinite_eq_atTop] using hInj.tendsto_cofinite

theorem chaconHeightTime_map_mem_free (m : ℕ) (hm : 0 < m) (q : Ultrafilter ℕ)
    (hq : (q : Filter ℕ) ≤ atTop) : q.map (chaconHeightTime m) ∈ freeUltrafilters (Multiplicative ℤ) :=
  (tendsto_chaconHeightTime_cofinite m hm).mono_left hq

/-- The Example 2 polynomial branch applies along any ultrafilter limit of
fixed multiples of the tower heights. -/
theorem example2_chaconTower_all_height_ultrafilters
    (m : ℕ) (q : Ultrafilter ℕ) (hq : (q : Filter ℕ) ≤ atTop) :
    let p := q.map (chaconHeightTime m)
    chaconTowerSystem.generatedSigma {p} = (inferInstance : MeasurableSpace (ChaconOdometer × Bool)) ∧
    ∀ {Y : Type*} [MeasurableSpace Y] (T : System (Multiplicative ℤ) Y), T.IsUMixing {p} →
      SpectrallyDisjoint chaconTowerSystem.koopmanZeroRep T.koopmanZeroRep := by
  dsimp only
  refine chaconTowerSystem.generated_and_spectrallyDisjoint_of_injective_limit _ ?_
  rw [ultrafilterOperator_chaconHeight_zero m q hq]
  exact chaconHeightPolynomialOperatorZero_injective m

end Mixing
end
