module

public import Sharp.Weak
public import Sharp.Product

/-! # Positive densities and stabilized coefficients -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {L H : ℕ → ℕ} {a : ℕ → ℤ → ℝ}

def weightedHaar (f : Torus → ℝ) := haarT.withDensity (fun x => ENNReal.ofReal (f x))

theorem weightedHaar_prob {f : Torus → ℝ} (hc : Continuous f)
    (hp : ∀ x, 0 < f x) (h : polyHat f 0 = 1) :
    IsProbabilityMeasure (weightedHaar f) := by
  have h' : (∫ x, f x ∂haarT) = 1 := by
    apply Complex.ofReal_injective
    simpa only [polyHat, neg_zero, charT_zero, one_mul, integral_complex_ofReal,
      Complex.ofReal_one] using h
  constructor
  rw [weightedHaar,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun x => (hp x).le),h',ENNReal.ofReal_one]

theorem weightedHaar_hat {f : Torus → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) (k : ℤ) :
    hat (weightedHaar f) k = polyHat f k := by
  rw [hat,weightedHaar,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold polyHat
  simp only [ENNReal.toReal_ofReal (hp _).le, Complex.real_smul,mul_comm]

def rieszStage (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) (m : ℕ) :
    ProbabilityMeasure Torus :=
  ⟨weightedHaar (partialProd L H a m), weightedHaar_prob (partialProd_cont ..)
    (partialProd_pos ha H m) (partialProd_init ha h m)⟩

theorem stage_hat (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) (m : ℕ) (k : ℤ) :
    hat (rieszStage ha h m) k = polyHat (partialProd L H a m) k :=
  weightedHaar_hat (partialProd_cont ..) (partialProd_pos ha H m) _

theorem stable_coeff (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H)
    {e : ℕ → ℤ} (hb : BoundedDigits L e) {m : ℕ} (hs : Stops e m) :
    ∀ᶠ n in atTop, hat (rieszStage ha h n) (value H m e) = coeffProd a e m := by
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [stage_hat,← value_extend H hs hn,partialProd_eval ha h hb]
  symm
  apply prod_subset (range_mono hn)
  intro i _ hi
  rw [hs i (by simpa using hi),(ha i).init, Complex.ofReal_one]

theorem absent_coeff (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H)
    {k : ℤ} (hk : ¬ ∃ e, Spells L H k e) (m : ℕ) :
    hat (rieszStage ha h m) k = 0 := by
  rw [stage_hat]
  by_contra hne
  obtain ⟨e,he,rfl⟩ := partialProd_support ha H m k hne
  exact hk (finite_spells he H m)

end Sharp
