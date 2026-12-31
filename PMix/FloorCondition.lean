module

public import PMix.FloorDiffuse

/-! # Conditioning a diffuse finite law of frequencies -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open Set PMix.Cascade
open scoped ENNReal Topology


variable {ν : Measure ℝ} [IsFiniteMeasure ν]

def standardize (h : ν Set.univ ≠ 0) : ProbabilityMeasure ℝ :=
  ⟨(ν Set.univ)⁻¹ • ν, ⟨by
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩

theorem standardize_diffuse {d : ℕ} {H : ℕ → Row d}
    (hd : Diffuse ν H) (h : ν Set.univ ≠ 0) :
    Diffuse (standardize h) H := by
  intro b hb
  let u := (ν Set.univ)⁻¹
  have hu : 0 < u.toReal := ENNReal.toReal_pos
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr h)
  obtain ⟨τ,hτ,ha⟩ := hd (b/(u.toReal*u.toReal)) (by positivity)
  refine ⟨τ,hτ,?_⟩
  filter_upwards [ha] with N hN
  change ((u • ν).prod (u • ν)).real _ < b
  rw [Measure.prod_smul_left,Measure.prod_smul_right,measureReal_def,
    Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < u.toReal*u.toReal)).mp hN

theorem standardize_integral (h : ν Set.univ ≠ 0) (g : ℝ → ℝ) :
    (∫ t, g t ∂ν) = ν.real Set.univ * (∫ t, g t ∂(standardize h : Measure ℝ)) := by
  change _ = _ * (∫ t, g t ∂((ν Set.univ)⁻¹ • ν))
  rw [integral_smul_measure,smul_eq_mul,measureReal_def,← mul_assoc,← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel h (measure_ne_top _ _),ENNReal.toReal_one,one_mul]

end PMix.Reversal.Chain
