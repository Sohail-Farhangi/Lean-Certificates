module

public import PCoeff.Tubes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # A finite grid on a segment in full ambient coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {A : Space d →ₗ[ℝ] Space d} {S C b r : ℝ}


open Metric
variable {p q L : ℝ}

def slab (x : Space d) (b L w : ℝ) :=
  ⋃ n ∈ Finset.range (⌊L/b⌋₊+1), closedBall (((n:ℝ)*b) • x) w

theorem slab_meas (x : Space d) (b L w : ℝ) : MeasurableSet (slab x b L w) :=
  MeasurableSet.biUnion (Set.to_countable _) (fun _ _ ↦ measurableSet_closedBall)

theorem slab_mem {x y : Space d} (hb : 0 < b) (hp : p ∈ Set.Icc (0:ℝ) L)
    (hx : ‖x‖ ≤ S) (hy : ‖y-p • x‖ ≤ q) :
    y ∈ slab x b L (q+b*S) := by
  let n := ⌊p/b⌋₊
  have h₁ : (n:ℝ)*b ≤ p := (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg hp.1 hb.le))
  have h₂ : p < ((n:ℝ)+1)*b := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
  have hn := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hp.2 hb.le))
  refine mem_iUnion₂.mpr ⟨n,Finset.mem_range.mpr hn,mem_closedBall.mpr ?_⟩
  refine (dist_triangle y (p • x) _).trans (add_le_add ?_ ?_)
  · rwa [dist_eq_norm]
  rw [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact mul_le_mul (by linarith) hx (norm_nonneg _) hb.le

theorem slab_volume (x : Space d) {w : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) (hb : 0 < b) :
    volume (slab x b L w) ≤ ENNReal.ofReal ((L/b + 1) * (2*w)^d) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp only [Real.volume_pi_closedBall _ hw,Fintype.card_fin,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (Nat.floor_le (div_nonneg hL hb.le)) le_rfl) (by positivity)

end Radial

end PMix.Fixed
