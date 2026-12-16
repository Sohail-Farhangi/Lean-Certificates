module
public import Katznelson.Weights
public import Katznelson.Empirical

/-! Normalized discrete spectral probabilities. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Finset
open scoped ENNReal

def fourier (μ : Measure Torus) (n : ℤ) := ∫ t, ch n t ∂μ

structure Block (m : ℕ) where
  F : Finset ℕ
  inside : F ⊆ range (m+1)
  ne : F.Nonempty
namespace Block
variable {m : ℕ} (B : Block m)

def mass (k : ℕ) : ℝ := weight B.F (k • root (period m)) / (B.F.card * (period m:ℝ))

theorem mass_nn (k : ℕ) : 0 ≤ B.mass k :=
  div_nonneg (weight_nonneg _ _) (by positivity)

theorem mass_sum : ∑ k ∈ range (period m), B.mass k = 1 := by
  have h := B.ne.card_pos
  unfold mass
  rw [← Finset.sum_div,total_weight B.inside,div_self]
  unfold period
  positivity

def atom (k : ℕ) := ENNReal.ofReal (B.mass k) • Measure.dirac (k • root (period m))

def law : ProbabilityMeasure Torus :=
  ⟨∑ k ∈ range (period m), B.atom k, by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [atom,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => B.mass_nn k),B.mass_sum,
      ENNReal.ofReal_one]⟩

theorem law_coe : (B.law : Measure Torus) = ∑ k ∈ range (period m), B.atom k := rfl

theorem lower_atom : ENNReal.ofReal (B.F.card / (period m:ℝ)) ≤ (B.law : Measure Torus) {0} := by
  rw [law_coe,Measure.finsetSum_apply]
  have h := B.ne.card_pos
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => B.atom k {0}) (fun _ _ => bot_le)
    (show 0 ∈ range (period m) by simp [period]))
  simp only [atom,Measure.smul_apply,smul_eq_mul,zero_smul,Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_singleton _),Pi.one_apply,mul_one,mass,weight_zero]
  apply ENNReal.ofReal_le_ofReal
  have hq : 0 < period m := by unfold period; omega
  apply le_of_eq
  field_simp

theorem law_zero {n : ℤ} (hn : n.natAbs ≤ m) (ha : ∀ i ∈ B.F, ∀ j ∈ B.F, (i:ℤ)+n ≠ j) :
    fourier B.law n = 0 := by
  rw [fourier,law_coe]
  have hint (k : ℕ) (_ : k ∈ range (period m)) : Integrable (ch n) (B.atom k) :=
    (integrable_dirac (f := ch n) (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  have he (k : ℕ) : (∫ t, ch n t ∂B.atom k) =
      ((weight B.F (k • root (period m)) : ℂ) * ch n (k • root (period m))) /
        ((B.F.card * (period m:ℝ) : ℝ) : ℂ) := by
    rw [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (B.mass_nn k),
      Complex.real_smul,mass,Complex.ofReal_div,div_mul_eq_mul_div]
  simp_rw [he]
  rw [← Finset.sum_div,zero_weight B.inside hn ha,zero_div]

end Block
end Katznelson
end
