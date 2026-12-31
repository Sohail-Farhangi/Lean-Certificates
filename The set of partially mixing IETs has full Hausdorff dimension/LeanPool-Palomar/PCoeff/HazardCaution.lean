module

public import PCoeff.HazardTune

/-! # Uniform directional estimate on any normalized width cap -/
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


open Hinge.Strand

def caution (p : Rows (Fin k)) (j w : Fin k) (a u D δ : ℝ) :=
  cap (1 : Fin k → ℝ) ∩ (stretch j w a u ⁻¹' alarm p D δ)

theorem caution_volume (p : Rows (Fin k)) (j w : Fin k)
    (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) (D δ : ℝ) :
    volume.real (caution p j w a u D δ) = weight (tuned j w a u) (alarm p D δ) := by
  have ht := (tune j w hu ha hh).1
  have he : caution p j w a u D δ =
      Matrix.toLin' (diagonal (tuned j w a u)) '' (cap (tuned j w a u) ∩ alarm p D δ) := by
    rw [caution,← ht.cap_diagonal]
    ext v

    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hv⟩
      rw [mem_preimage,cancel_tune j w (hu.trans_le ha) hu,alarm_iff (by norm_num : (0:ℝ)<2)] at hv
      exact ⟨y,⟨hy,hv⟩,rfl⟩
    rintro ⟨y,⟨hy,hv⟩,rfl⟩
    refine ⟨⟨y,hy,rfl⟩,?_⟩
    rwa [mem_preimage,cancel_tune j w (hu.trans_le ha) hu,alarm_iff (by norm_num : (0:ℝ)<2)]
  rw [he,measureReal_def,Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,
    abs_of_pos ht.prod_pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal ht.prod_pos.le]
  rfl

theorem cautioned (p : Rows (Fin k)) (j w : Fin k)
    (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) (hD : 1 ≤ D) (hd : 0 ≤ δ) :
    volume.real (caution p j w a u D δ) ≤ δ * tariff k (2/u) D := by
  have : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_le w.val |>.trans_lt w.isLt)⟩
  rw [caution_volume p j w hu ha hh]
  exact alarm_bound p (tune j w hu ha hh).1 (tune j w hu ha hh).2 hD hd

end Hazard
end Prism
end PMix.Fixed
