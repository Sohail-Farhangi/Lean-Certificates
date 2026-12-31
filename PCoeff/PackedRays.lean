module

public import PCoeff.MissedGrid

/-! # Transferring the missed-locus bound to packed rays -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}

open Radial Radial.Upper Metric
variable {b t : ℝ}

open PMix.SectionMap
open scoped Pointwise


theorem shift_fringe (hx : x ∈ missed p r W) (ht : t ∈ Icc (1:ℝ) (1+3*k))
    (hb : 0 < b) (hb' : b ≤ 1) (hd : ‖y-t • x‖ ≤ b) :
    y + shift b ∈ stretch k • fringe p r W (3*b) := by
  have hc := stretch_pos k
  have ht' : 0 < t := zero_lt_one.trans_le ht.1
  refine ⟨_,⟨shift_cap hx.1 ht hb hb' hd,(stretch k)⁻¹ • (t • x),?_,?_⟩,
    smul_inv_smul₀ hc.ne' _⟩
  · intro hu
    have ha := seen_smul (seen_smul hu hc) (inv_pos.mpr ht')
    rw [smul_inv_smul₀ hc.ne',inv_smul_smul₀ ht'.ne'] at ha
    exact hx.2 ha
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (stretch_ge k))).trans (shift_close hb hd)

theorem packed_rays [NeZero k] (hb : 0 < b) (hb' : b ≤ 1)
    {E : Finset (Fin k → ℝ)} (he : (E : Set _) ⊆ missed p r W) (h : apart b E) :
    (E.card:ℝ)*levels b*(2*b)^k ≤ (stretch k)^k * volume.real (fringe p r W (3*b)) := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  let T := (fun z : Fin k → ℝ ↦ z + shift b) ⁻¹' (stretch k • fringe p r W (3*b))
  have hu : (⋃ z, points k b E z) ⊆ T := by
    intro y hy
    obtain ⟨⟨⟨x,hx⟩,i⟩,hi⟩ := mem_iUnion.mp hy
    exact shift_fringe (he hx) (scalars hk hb i) hb hb' (by
      rw [← dist_eq_norm]; exact mem_closedBall.mp hi)
  have hm : volume T = ENNReal.ofReal (stretch k ^ k) * volume (fringe p r W (3*b)) := by
    unfold T
    rw [measure_preimage_add_right,
      Measure.addHaar_smul_of_nonneg _ (stretch_pos k).le,Module.finrank_pi,Fintype.card_fin]
  rw [← union_volume hk hb (missed_normal p r W) he h]
  refine (measureReal_mono hu ?_).trans_eq ?_
  · rw [hm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fringe_finite _ _ _ _)
  rw [measureReal_def,hm,ENNReal.toReal_mul,ENNReal.toReal_ofReal
    (pow_nonneg (stretch_pos _).le _)]
  rfl

end Speed

end PMix.Fixed
