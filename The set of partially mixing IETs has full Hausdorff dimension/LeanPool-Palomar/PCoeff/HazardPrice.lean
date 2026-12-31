module

public import PCoeff.HazardAlarm
public import PCoeff.HazardSize
public import PCoeff.HazardBound

/-! # Uniform probability bound up to a matrix-size cutoff -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Suspend Real

def tariff (k : ℕ) (R D : ℝ) := (k:ℝ) * (log R + log D)

theorem alarm_bound [NeZero k] (p : Rows (Fin k)) (hx : Tall x)
    (hs : ∀ i, x i ≤ R) (hD : 1 ≤ D) (hd : 0 ≤ δ) :
    weight x (alarm p D δ) ≤ δ * tariff k R D := by
  have hb : 0 ≤ tariff k R D := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (log_nonneg ((hx 0).trans (hs _))) (log_nonneg hD))
  refine le_trans (hx.weight_mono ?_) (threat_bound hx hb hd p (⌊D⌋₊+1))
  rintro y ⟨l,e,⟨q,h⟩,hl,⟨z,hz,rfl⟩,hy⟩
  rw [cancel' h] at hy
  have he := (length_count _).trans hl
  have hn : (l++[e]).length ≤ ⌊D⌋₊ := Nat.le_floor he
  have hm := log_le_log (length_pos _) hl
  refine ⟨l,e,q,z,?_,h,h.width_iff.mpr ⟨hz,rfl⟩,?_,hy⟩
  · simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  exact (charge_bound hx hs h).trans (mul_le_mul_of_nonneg_left (add_le_add_right hm _)
    (Nat.cast_nonneg _))

theorem alarm_volume [NeZero k] (p : Rows (Fin k)) (hx : Tall x)
    (hs : ∀ i, x i ≤ R) (hD : 1 ≤ D) (hd : 0 ≤ δ) :
    volume (cap x ∩ alarm p D δ) ≤ ENNReal.ofReal (δ * tariff k R D / ∏ i, x i) := by
  have hh := (le_div_iff₀' hx.prod_pos).mpr (alarm_bound p hx hs hD hd)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (hx.cut_finite _)] using
    ENNReal.ofReal_le_ofReal hh

end Hazard
end Prism
end PMix.Fixed
