module

public import PCoeff.GleamLimits
public import PCoeff.HazardDecay

/-! # Removing the very short dyadic range -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


open Real
def earlyScale (u : ℝ) := (8*(size u)^3)⁻¹
def earlySteps (u : ℝ) := steps (earlyScale u) + 1

theorem early_zero : Tendsto earlyScale (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hh : Tendsto (fun u ↦ 8 * (size u)^3) (𝓝[>] 0) atTop :=
    ((size_top.atTop_mul_atTop₀ size_top).atTop_mul_atTop₀ size_top |>.const_mul_atTop (by norm_num : (0:ℝ)<8))
      |>.congr fun u ↦ by ring
  exact tendsto_inv_atTop_nhdsGT_zero.comp hh

theorem early_max (h : earlyScale u ∈ Ioo (0:ℝ) 1) :
    8*(size u)^3 < 2^earlySteps u := by
  have hh := (span_last h).2
  rw [point,mul_left_comm,← pow_succ',mul_comm] at hh
  rw [← inv_inv (8*(size u)^3),inv_eq_one_div,div_lt_iff₀ (show 0 < (8*(size u)^3)⁻¹ from h.1)]
  exact hh

theorem early_ratio : Tendsto (fun u ↦ size (earlyScale u) / size u)
    (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun u ↦ log (size u) / size u) (𝓝[>] 0) (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp size_top
  have hm := (tendsto_const_nhds (x:=log 8) |>.div_atTop size_top).add (ht.const_mul 3)
  rw [mul_zero,add_zero] at hm
  refine hm.congr' ?_
  filter_upwards [unit_small] with u hu
  have hp := steps_pos hu
  rw [show size (earlyScale u) = log 8 + 3*log (size u) by
    rw [size,earlyScale,one_div,inv_inv,log_mul (by norm_num) (by positivity),log_pow]
    norm_num,add_div,mul_div_assoc]

theorem early_count : Tendsto (fun u ↦ (earlySteps u:ℝ)/size u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hh := ((steps_limit.comp early_zero).mul early_ratio).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop size_top)
  rw [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [early_zero.eventually unit_small] with u hu
  have hp := steps_pos hu
  simp only [Function.comp_apply,earlySteps,Nat.cast_add,Nat.cast_one,add_div]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']

end Strand

end Hinge

end Prism
end PMix.Fixed
