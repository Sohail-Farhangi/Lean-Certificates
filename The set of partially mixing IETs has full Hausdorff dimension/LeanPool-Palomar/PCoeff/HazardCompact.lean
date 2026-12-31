module

public import PCoeff.HazardCaution
public import PCoeff.MeshLead

/-! # An estimate on an arbitrary bounded portion of a normalized band -/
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


open Hinge.Strand Module
open scoped Pointwise

def cropCap (p : Rows (Fin k)) (j w : Fin k) (a u D δ R : ℝ) :=
  (R • caution p j w a u D δ) ×ˢ chest (fun _ : Fin k ↦ R)

theorem compact_volume (p : Rows (Fin k)) (j w : Fin k)
    (hu : 0 < u) (ha : u ≤ a) (hh : a ≤ 1) (hD : 1 ≤ D) (hd : 0 ≤ δ) (hr : 0 < R) :
    volume (cropCap p j w a u D δ R) ≤
      ENNReal.ofReal (R^k*(δ * tariff k (2/u) D)*(2*R)^k) := by
  have hf : volume (caution p j w a u D δ) ≠ ∞ :=
    (tall_one k).cut_finite _

  have h := cautioned p j w hu ha hh hD hd
  have he := ENNReal.ofReal_le_ofReal h
  rw [measureReal_def,ENNReal.ofReal_toReal hf] at he
  have hc : volume (chest (fun _ : Fin k ↦ R)) = ENNReal.ofReal ((2*R)^k) := by
    rw [chest_vol (x:=fun _ : Fin k ↦ R) (fun _ ↦ hr.le)]
    simp
  have ht : 0 ≤ δ * tariff k (2/u) D := measureReal_nonneg.trans h
  rw [cropCap,Measure.volume_eq_prod,Measure.prod_prod,hc,
    Measure.addHaar_smul_of_nonneg volume hr.le,finrank_pi,Fintype.card_fin,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
  gcongr

theorem inside_cap (_L : Hinge.Fan p i j w) (ha : 0 < a) (hu : 0 < u)
    (hr : 0 < R) (hx : (x,z) ∈ facets p i j w a u)
    (hm : max (∑ m, x m) (∑ m, |z m|) ≤ R) (hd : stretch j w a u x ∈ alarm p D δ) :
    (x,z) ∈ cropCap p j w a u D δ R := by
  have h : Cavity.Shard p i j w a u (stretch j w a u x) (Hinge.pinch i w (u/a) z) := hx.1
  have hp (m) : 0 < x m := by
    have hh := h.positive m
    rw [stretch_at] at hh
    apply pos_of_mul_pos_right hh
    unfold ratios
    split_ifs <;> positivity
  refine ⟨⟨R⁻¹ • x,⟨(cap_one _).mpr ⟨fun m ↦ mul_pos (inv_pos.mpr hr) (hp _),?_⟩,?_⟩,
    smul_inv_smul₀ hr.ne' x⟩,chest_in.mpr fun m ↦ ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,inv_mul_le_iff₀ hr,mul_one]
    exact (max_le_iff.mp hm).1
  · rw [mem_preimage,map_smul]
    exact alarm_smul hd (inv_pos.mpr hr)
  exact (Finset.single_le_sum (f:=fun t ↦ |z t|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ m)).trans (max_le_iff.mp hm).2

end Hazard
end Prism
end PMix.Fixed
