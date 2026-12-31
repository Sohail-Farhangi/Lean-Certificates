module

public import PCoeff.FinitePlan

/-! # One choice of depth for both charts and all schedules -/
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
variable {ι α : Type} {G : Gauge α} {p : ℝ}

namespace Charts
open Site
variable (A : Charts G d) {D : ι → Site α} {l m : List ι} {n : ℕ}

variable {A} {M : ℕ} {W B ε K : ℝ}


structure Depth (A : Charts G d) (M : ℕ) : Prop where
  stop : 1 ≤ M*G.z
  width : 2 ≤ A.F.a*M
  time : 8*log 2*((d-1:ℕ):ℝ) ≤ M
  fastF : A.F.fast M
  fastR : A.R.fast M

theorem eventually_fast (T : Plane G d) : ∀ᶠ M : ℕ in atTop, T.fast M := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (8*log 2/T.a))] with M hM
  exact (div_le_iff₀' T.positive).mp hM

theorem depth_exists (A : Charts G d) : ∃ M, Depth A M := by
  suffices h : ∀ᶠ M in atTop, Depth A M from h.exists
  have ht : Tendsto (fun n : ℕ ↦ (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/G.z)),
    ht.eventually (eventually_ge_atTop (2/A.F.a)),ht.eventually
    (eventually_ge_atTop (8*log 2*((d-1:ℕ):ℝ))),eventually_fast A.F,eventually_fast A.R]
    with M hm hf ht' hs hr
  exact ⟨(div_le_iff₀ G.zpos).mp hm,(div_le_iff₀' A.F.positive).mp hf,ht',hs,hr⟩

theorem Depth.reach (h : Depth A M) (n : ℕ) :
    (n:ℝ)/2 ≤ ((M*n:ℕ):ℝ)*G.z := by
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right h.stop (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Nat.cast_nonneg (α:=ℝ) n]

theorem Depth.small (h : Depth A M) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, M*n ≤ q →
      A.F.D * exp (-A.F.a * q) ≤ exp (-(n:ℝ))/2 := by
  have ht : Tendsto (fun n : ℕ ↦ A.F.D * exp (-(n:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul A.F.D
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn q hq
  have ha : (M:ℝ)*n ≤ q := by exact_mod_cast hq
  have he : -A.F.a * ↑q ≤ -(n:ℝ) + -(n:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left ha A.F.positive.le,
      mul_le_mul_of_nonneg_right h.width (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) A.F.bound).trans ?_
  rw [exp_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hn.le (exp_pos _).le).trans_eq (by ring)

end Charts

end Radial

end PMix.Fixed
