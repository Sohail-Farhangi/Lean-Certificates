module

public import PCoeff.SpanCaution
public import PCoeff.HazardCompact

/-! # Simultaneous alarms on a bounded normalized box -/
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

open Hinge.Strand Hinge.Strand.Plume
variable {P : Plan k} {t Q K : ℝ}

open Hinge.Strand Module
open scoped Pointwise

def cropCap (p : Rows (Fin k)) (P : Plan k) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (a t D δ R : ℝ) :=
  (R • caution p P φ a t D δ) ×ˢ chest (fun _ : Fin k ↦ R)

theorem compact_volume (p : Rows (Fin k)) (P : Plan k) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) (ht' : a*t ∈ Icc u 2) (hD : 1 ≤ D) (hd : 0 ≤ δ) (hr : 0 < R) :
    volume (cropCap p P φ a t D δ R) ≤
      ENNReal.ofReal (R^k*((2:ℝ)^k * δ * tariff k (2/u) D)*(2*R)^k) := by
  have hf : volume (caution p P φ a t D δ) ≠ ∞ :=
    (tall_one k).cut_finite _

  have h := cautioned p P φ hu ha hh ht' hD hd
  have he := ENNReal.ofReal_le_ofReal h
  rw [measureReal_def,ENNReal.ofReal_toReal hf] at he
  have hc : volume (chest (fun _ : Fin k ↦ R)) = ENNReal.ofReal ((2*R)^k) := by
    rw [chest_vol (x:=fun _ : Fin k ↦ R) (fun _ ↦ hr.le)]
    simp
  have ht : 0 ≤ (2:ℝ)^k * δ * tariff k (2/u) D := measureReal_nonneg.trans h
  rw [cropCap,Measure.volume_eq_prod,Measure.prod_prod,hc,
    Measure.addHaar_smul_of_nonneg volume hr.le,finrank_pi,Fintype.card_fin,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  gcongr


theorem inside_cap (ha : 0 < a) (ht : 0 < t) (hr : 0 < R)
    (hx : ∀ i, 0 < P.expand a t x i) (hw : ∑ i, x i ≤ R)
    (hz : ∀ i, |z i| ≤ R) (hd : P.expand a t x ∈ alarm φ p D δ) :
    (x,z) ∈ cropCap p P φ a t D δ R := by
  have hp (m) : 0 < x m := by
    have hh := hx m
    rw [P.expand_at] at hh
    apply pos_of_mul_pos_right hh
    unfold Plan.horizontal
    split_ifs <;> positivity
  refine ⟨⟨R⁻¹ • x,⟨(cap_one _).mpr ⟨fun m ↦ mul_pos (inv_pos.mpr hr) (hp _),?_⟩,?_⟩,
    smul_inv_smul₀ hr.ne' x⟩,chest_in.mpr hz⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_le_iff₀ hr,mul_one] using hw
  rw [mem_preimage,map_smul]
  exact alarm_smul hd (inv_pos.mpr hr)

end Span
end Hazard
end Prism
end PMix.Fixed
