module

public import PCoeff.SpanAdjust
public import PCoeff.HazardCaution

/-! # A uniform bound for alarms measured in a plan chart -/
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

def caution (p : Rows (Fin k)) (P : Plan k) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (a t D δ : ℝ) :=
  cap (1 : Fin k → ℝ) ∩ (P.expand a t ⁻¹' alarm φ p D δ)

theorem caution_volume (p : Rows (Fin k)) (P : Plan k) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) (ht' : a*t ∈ Icc u 2) (D δ : ℝ) :
    volume.real (caution p P φ a t D δ) = weight (adjust P a t) (alarm φ p D δ) := by
  have ht := (adjust_bounds P hu ha hh ht').1
  have he : caution p P φ a t D δ =
      Matrix.toLin' (diagonal (adjust P a t)) '' (cap (adjust P a t) ∩ alarm φ p D δ) := by
    rw [caution,← ht.cap_diagonal]
    ext v

    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hv⟩
      rw [mem_preimage,cancel_adjust P (hu.trans_le ha) (hu.trans_le ht'.1),alarm_iff (by norm_num : (0:ℝ)<2)] at hv
      exact ⟨y,⟨hy,hv⟩,rfl⟩
    rintro ⟨y,⟨hy,hv⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rwa [mem_preimage,cancel_adjust P (hu.trans_le ha) (hu.trans_le ht'.1),alarm_iff (by norm_num : (0:ℝ)<2)]
  rw [he,measureReal_def,Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,
    abs_of_pos ht.prod_pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.prod_pos.le]
  rfl

theorem cautioned (p : Rows (Fin k)) (P : Plan k) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) (ht' : a*t ∈ Icc u 2) (hD : 1 ≤ D) (hd : 0 ≤ δ) :
    volume.real (caution p P φ a t D δ) ≤ (2:ℝ)^k * δ * tariff k (2/u) D := by
  have : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_le P.win.val |>.trans_lt P.win.isLt)⟩
  rw [caution_volume p P φ hu ha hh ht']
  exact alarm_bound p (adjust_bounds P hu ha hh ht').1 (adjust_bounds P hu ha hh ht').2 hD hd


end Span
end Hazard
end Prism
end PMix.Fixed
