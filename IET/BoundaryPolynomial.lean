module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Uniqueness of Laurent polynomials for the phase law
No absolute continuity hypothesis on any coordinate is required. In adapted coordinates
the phase law is a product of atomless laws, one of which can be singular.
-/

@[expose] public section

noncomputable section

namespace IET.Boundary

open MeasureTheory Finset

variable {α : Type*} [MeasurableSpace Circle]

/-- A Laurent polynomial in one variable may be presented with repeated exponents.
A single nonzero collected coefficient suffices. -/
theorem one_coordinate (μ : Measure Circle) [NullSingletonClass μ]
    (s : Finset α) (d : α → ℤ) (c : α → ℂ)
    (a : α) (ha : a ∈ s) (hc : ∑ i ∈ s with d i = d a, c i ≠ 0) :
    ∀ᵐ z : Circle ∂μ, ∑ i ∈ s, c i * (z : ℂ) ^ d i ≠ 0 := by
  classical
  let m := s.inf' ⟨a,ha⟩ d
  let k := fun i ↦ (d i - m).toNat
  have hk (i) (hi : i ∈ s) : (k i : ℤ) = d i - m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le d hi))
  let p := ∑ i ∈ s, Polynomial.monomial (k i) (c i)
  have hp : p ≠ 0 := by
    have hpa : p.coeff (k a) = ∑ i ∈ s with d i = d a, c i := by
      unfold p
      rw [Polynomial.finsetSum_coeff, sum_filter]
      apply sum_congr rfl
      intro i hi
      have he : k i = k a ↔ d i = d a := by
        have := hk i hi
        have := hk a ha
        omega
      simp only [Polynomial.coeff_monomial, he]
    intro h
    apply hc
    rw [← hpa, h, Polynomial.coeff_zero]
  have hz : ∀ᵐ z : Circle ∂μ, p.eval (z : ℂ) ≠ 0 := by
    have hi : Function.Injective (fun z : Circle ↦ (z : ℂ)) := Subtype.val_injective
    exact ((Polynomial.finite_setOfPred_isRoot hp).preimage hi.injOn).countable.ae_notMem μ
  filter_upwards [hz] with z h
  have he : p.eval (z : ℂ) = (∑ i ∈ s, c i * (z : ℂ) ^ d i) * (z : ℂ) ^ (-m) := by
    unfold p
    rw [Polynomial.eval_finsetSum, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [Polynomial.eval_monomial, ← zpow_natCast, hk i hi, sub_eq_add_neg,
      zpow_add₀ (Circle.coe_ne_zero z), mul_assoc]
  intro hzero
  apply h
  rw [he, hzero, zero_mul]

/-- Multivariate Laurent evaluation, in integral coordinates. -/
def evalBox {k : ℕ} (s : Finset α) (d : α → Fin k → ℤ) (c : α → ℂ) (z : Fin k → Circle) :
    ℂ := ∑ i ∈ s, c i * ∏ j, (z j : ℂ) ^ d i j

theorem evalBox_unique [BorelSpace Circle] {k : ℕ} (μ : Fin k → Measure Circle)
    [∀ j, NullSingletonClass (μ j)] [∀ j, SigmaFinite (μ j)]
    (s : Finset α) (d : α → Fin k → ℤ) (c : α → ℂ)
    (a : α) (ha : a ∈ s) (hc : c a ≠ 0) (hu : ∀ i ∈ s, d i = d a → i = a) :
    ∀ᵐ z ∂Measure.pi μ, evalBox s d c z ≠ 0 := by
  classical
  induction k generalizing s with
  | zero =>
    refine .of_forall fun z ↦ ?_
    rw [evalBox, sum_eq_single_of_mem a ha]
    · simpa using hc
    · intro i hi hia
      exact (hia (hu i hi (Subsingleton.elim _ _))).elim
  | succ k ih =>
    let t := s.filter (fun i ↦ d i 0 = d a 0)
    let e := fun i (j : Fin k) ↦ d i j.succ
    have hu' (i) (hi : i ∈ t) (h : e i = e a) : i = a := by
      obtain ⟨his,h0⟩ := mem_filter.mp hi
      apply hu i his
      funext j
      exact Fin.cases h0 (fun l ↦ congrFun h l) j
    have ht := ih (fun j ↦ μ j.succ) t e (mem_filter.mpr ⟨ha,rfl⟩) hu'
    let f := fun (x : Circle) (y : Fin k → Circle) ↦
      ∑ i ∈ s, (c i * ∏ j, (y j : ℂ) ^ e i j) * (x : ℂ) ^ d i 0
    have hm : MeasurableSet {p : Circle × (Fin k → Circle) | f p.1 p.2 ≠ 0} := by
      have hf : Measurable (fun p : Circle × (Fin k → Circle) ↦ f p.1 p.2) := by
        unfold f
        fun_prop
      exact (measurableSet_eq_fun hf measurable_const).compl
    have he : ∀ᵐ p ∂(μ 0).prod (Measure.pi (fun j : Fin k ↦ μ j.succ)), f p.1 p.2 ≠ 0 := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      apply (Measure.ae_ae_comm hm).mpr
      filter_upwards [ht] with y hy
      exact one_coordinate (μ 0) s (fun i ↦ d i 0)
        (fun i ↦ c i * ∏ j, (y j : ℂ) ^ e i j) a ha hy
    have hp := measurePreserving_piFinSuccAbove (α := fun _ ↦ Circle) μ 0
    filter_upwards [hp.quasiMeasurePreserving.ae he] with z hz
    have hv : evalBox s d c z = f (z 0) (fun j ↦ z j.succ) := by
      unfold evalBox f
      apply sum_congr rfl
      intro i _
      rw [Fin.prod_univ_succ]
      unfold e
      ring
    rw [hv]
    exact hz

/-- Polynomial uniqueness on the full lattice under the product phase law. -/
theorem polynomial_unique [BorelSpace Circle] {k : ℕ} (μ : Fin k → Measure Circle)
    [∀ j, NullSingletonClass (μ j)] [∀ j, SigmaFinite (μ j)]
    (c : (Fin k → ℤ) → ℂ) (hs : (Function.support c).Finite) (hc : c ≠ 0) :
    ∀ᵐ z ∂Measure.pi μ, ∑ᶠ i : Fin k → ℤ, c i * ∏ j, ((z j : Circle) : ℂ) ^ i j ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hc
  have h := evalBox_unique μ hs.toFinset id c a (hs.mem_toFinset.mpr ha) ha
    (fun _ _ h ↦ h)
  filter_upwards [h] with z hz
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset)]
  · exact hz
  intro i hi
  apply hs.mem_toFinset.mpr
  intro hzero
  apply hi
  change c i = 0 at hzero
  simp [hzero]

/-- Agreement on a subset of positive measure determines all coefficients. -/
theorem agreement [BorelSpace Circle] {k : ℕ} (μ : Fin k → Measure Circle)
    [∀ j, NullSingletonClass (μ j)] [∀ j, SigmaFinite (μ j)]
    (s : Finset α) (d : α → Fin k → ℤ) (hd : Function.Injective d)
    (c b : α → ℂ) {E : Set (Fin k → Circle)} (hpos : 0 < Measure.pi μ E)
    (he : evalBox s d c =ᵐ[(Measure.pi μ).restrict E] evalBox s d b) :
    ∀ i ∈ s, c i = b i := by
  intro i hi
  by_contra hn
  have hc : (c-b) i ≠ 0 := sub_ne_zero.mpr hn
  have hz := evalBox_unique μ s d (c-b) i hi hc (fun _ _ h ↦ hd h)
  have hh := (ae_restrict_of_ae (s := E) hz).and he
  have h' : ∀ᵐ _z ∂(Measure.pi μ).restrict E, False := by
    filter_upwards [hh] with z h
    apply h.1
    simp only [evalBox, Pi.sub_apply, sub_mul, sum_sub_distrib, sub_eq_zero]
    exact h.2
  rw [ae_iff] at h'
  exact hpos.ne' (by simpa using h')

end IET.Boundary

end
