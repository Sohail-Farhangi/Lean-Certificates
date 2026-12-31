module

public import PCoeff.Tail
public import PCoeff.StopScales

/-! # A uniform interval of permissible tilts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure
open scoped Classical
variable {ι α : Type*} [Fintype ι] {P : Law ι} {G : Gauge α} {y : ι → Space d}
  {B A L p δ V : ℝ} {j n q : ℕ}


/-- L is the number of split returns per sampled scale; it does not depend
on the dictionary or the prescribed words. -/
structure Tilt (G : Gauge α) (L p : ℝ) : Prop where
  mem : p ∈ Icc G.a G.b
  near : (G.b-G.a)/2 ≤ p-G.a
  slow : (G.b-p)*G.cap*L ≤ log 2

theorem tilt_eventual (G : Gauge α) (L : ℝ) :
    ∀ᶠ p in 𝓝[<] G.b, Tilt G L p := by
  have h : Continuous fun p : ℝ ↦ (G.b-p)*G.cap*L := by fun_prop
  have ht := h.continuousWithinAt (x := G.b) (s := Iio G.b)
  have hl : (G.b-G.b)*G.cap*L < log 2 := by linarith [log2_low]
  have he : (G.b-G.a)/2 + G.a < G.b := by linarith [G.ab]
  filter_upwards [ht.eventually (gt_mem_nhds hl),Ioo_mem_nhdsLT he] with p hp hp'
  exact ⟨⟨by linarith [G.ab,hp'.1],hp'.2.le⟩,by linarith [hp'.1],le_of_lt hp⟩

theorem discrete_tail (hL : 8*log 2*((d-1:ℕ):ℝ) ≤ L) (hq : L*j ≤ q) :
    exp (-(q:ℝ)) ≤ rad j ^ (d-1) := by
  rw [rad_formula,← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg j : (0:ℝ) ≤ j),hq]

theorem discrete_cap (hT : Tilt G L p) (hq : (q:ℝ) ≤ L*j+B) :
    exp ((G.b-p)*(G.cap*q)) ≤ (2:ℝ)^j * exp ((G.b-p)*G.cap*B) := by
  have h₁ := mul_le_mul_of_nonneg_left hq
    (mul_nonneg (sub_nonneg.mpr hT.mem.2) G.cap_pos.le)
  nth_rw 1 [← Real.exp_log (show (0:ℝ) < 2 by norm_num)]
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [h₁,mul_le_mul_of_nonneg_right hT.slow (Nat.cast_nonneg j : (0:ℝ) ≤ j)]

end Radial

end PMix.Fixed
