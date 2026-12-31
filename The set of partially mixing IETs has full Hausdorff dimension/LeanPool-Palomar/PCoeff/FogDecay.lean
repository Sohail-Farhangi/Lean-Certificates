module

public import PCoeff.FogWindow
public import PCoeff.Scale

/-! # Negligibility of a bound with no logarithmic loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}


theorem decay {α : Type} [MeasurableSpace α] {μ : Measure α} (Y : ℝ → Set α)
    (V : ℝ≥0∞) (hv : 0 < V ∧ V < ∞) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u ∈ Ioc (0:ℝ) 1, V * μ (Y u) ≤ ENNReal.ofReal (K*u^(k-1))) :
    Tendsto (fun u ↦ μ.real (Y u) / scale k u) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ ↦ Real.log (1/u)) (𝓝[>] 0) atTop := by
    refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun u ↦ ?_
    simp only [Function.comp_apply,one_div,Real.log_inv]
  have hm : Tendsto (fun u : ℝ ↦ (K / V.toReal) / Real.log (1/u)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm ?_ ?_
  · filter_upwards [unit_small] with u hu using div_nonneg measureReal_nonneg (scale_pos k hu).le
  filter_upwards [unit_small] with u hu
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h u ⟨hu.1,hu.2.le⟩)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hK (pow_nonneg hu.1.le _))] at he
  have hp := ENNReal.toReal_pos_iff.mpr hv
  have hu' := pow_pos hu.1 (k-1)
  rw [scale,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_iff₀ hu' hp).mpr (by
    rw [mul_comm]; exact he)) (Real.log_pos ((one_lt_div hu.1).mpr hu.2)).le

end Strand

end Hinge

end Prism
end PMix.Fixed
