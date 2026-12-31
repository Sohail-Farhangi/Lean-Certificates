module

public import PCoeff.LinearVolume
public import PMix.ConeNormal

/-! # Preservation of the linear sublevel bound by projective normalization -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Band
open Matrix Finset Metric
open scoped Matrix
variable {x y z : Space d} {i j : Fin d} {m n : ℕ} {t : ℝ}


theorem radial {b : ℝ} (hy : t⁻¹ • x ∈ strip y i b) (ht : t ∈ Ioc (0:ℝ) 1) :
    x ∈ strip y i b := by
  have h : t • (t⁻¹ • x) = x := smul_inv_smul₀ ht.1.ne' x
  rw [← h]
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy.1
  rw [smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hy.2

open PMix.SectionMap

theorem simplex_bound (hy : y i ≠ 0) (ht : 0 < t) :
    (coneVolume d).real (strip y i t) ≤ 8^d*t := by
  have h : coneVolume d (strip y i t) ≤ ENNReal.ofReal (8^d*t) := by
    rw [coneVolume_apply (strip_meas y i t)]
    refine le_trans (measure_mono ?_) (strip_volume hy ht)
    exact fun x hx ↦ radial hx.1 hx.2.2
  simpa only [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ (8:ℝ)^d*t)]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end Band

end Radial

end PMix.Fixed
