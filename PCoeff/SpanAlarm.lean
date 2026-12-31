module

public import PCoeff.SpanPath
public import PCoeff.HazardPrice

/-! # Linear near-cancellation alarm up to a prescribed return size -/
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

namespace Span
open Suspend Real
variable {φ : (Fin k → ℝ) →ₗ[ℝ] ℝ}

def alarm (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (p : Rows (Fin k)) (D δ : ℝ) :=
  {y : Fin k → ℝ | ∃ l e, (∃ q, Walk p (l++[e]) q) ∧ Speed.length (l++[e]) ≤ D ∧
    y ∈ raw (l++[e]) ∧ undo (l++[e]) y ∈ strip φ e.winner e.loser δ}

theorem strip_meas (i j : Fin k) (δ : ℝ) : MeasurableSet (strip φ i j δ) := by
  by_cases h : φ (Pi.single i 1) = 1
  · simp only [strip,h,true_and]
    exact measurableSet_le φ.continuous_of_finiteDimensional.abs.measurable
      (measurable_const.mul (measurable_pi_apply j))
  simp [strip,h]

theorem alarm_meas (p : Rows (Fin k)) (D δ : ℝ) : MeasurableSet (alarm φ p D δ) := by
  unfold alarm
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun e ↦ ?_
  by_cases h : (∃ q, Walk p (l++[e]) q) ∧ Speed.length (l++[e]) ≤ D
  · obtain ⟨⟨q,hw⟩,hd⟩ := h
    have hh : ∃ q, Walk p (l++[e]) q := ⟨q,hw⟩
    simp only [hh,hd,true_and,ofPred_and]
    exact hw.raw_open.measurableSet.inter ((strip_meas ..).preimage
        (undo (l++[e])).continuous_of_finiteDimensional.measurable)
  simp only [← and_assoc,h,false_and]
  simp

theorem alarm_smul (h : y ∈ alarm φ p D δ) (ha : 0 < a) : a • y ∈ alarm φ p D δ := by
  obtain ⟨l,e,hg,hd,hy,hz⟩ := h
  refine ⟨l,e,hg,hd,raw_smul hy ha,?_⟩
  unfold strip at hz ⊢
  simp only [mem_ofPred_eq,map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ha,mul_left_comm δ a,
    mul_le_mul_iff_right₀ ha]
  exact hz

theorem alarm_iff (ha : 0 < a) : a • y ∈ alarm φ p D δ ↔ y ∈ alarm φ p D δ :=
  ⟨fun h ↦ by simpa only [inv_smul_smul₀ ha.ne'] using alarm_smul h (inv_pos.mpr ha),
    fun h ↦ alarm_smul h ha⟩

theorem alarm_bound [NeZero k] (p : Rows (Fin k)) (hx : Tall x)
    (hs : ∀ i, x i ≤ R) (hD : 1 ≤ D) (hd : 0 ≤ δ) :
    weight x (alarm φ p D δ) ≤ (2:ℝ)^k * δ * tariff k R D := by
  have hb : 0 ≤ tariff k R D := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (log_nonneg ((hx 0).trans (hs _))) (log_nonneg hD))
  refine le_trans (hx.weight_mono ?_) (threat_bound (φ:=φ) hx hb hd p (⌊D⌋₊+1))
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
    volume (cap x ∩ alarm φ p D δ) ≤ ENNReal.ofReal ((2:ℝ)^k * δ * tariff k R D / ∏ i, x i) := by
  have hh := (le_div_iff₀' hx.prod_pos).mpr (alarm_bound (φ:=φ) p hx hs hD hd)
  simpa only [measureReal_def,ENNReal.ofReal_toReal (hx.cut_finite _)] using
    ENNReal.ofReal_le_ofReal hh


end Span
end Hazard
end Prism
end PMix.Fixed
