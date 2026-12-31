module

public import PCoeff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The dimension loss scale in Theorem C -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

theorem unit_small : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with u h h' using ⟨h,h'⟩

theorem scale_pos (k : ℕ) (h : u ∈ Ioo (0:ℝ) 1) : 0 < scale k u :=
  mul_pos (pow_pos h.1 _) (Real.log_pos ((one_lt_div h.1).mpr h.2))

theorem scale_tiny (hk : 4 ≤ k) :
    Tendsto (scale k) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < ((k-1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := (tendsto_log_mul_rpow_nhdsGT_zero hp).neg
  rw [neg_zero] at h
  refine h.congr fun u ↦ ?_
  simp only [Real.rpow_natCast,scale,one_div,Real.log_inv]
  ring

theorem tilt_tends (hk : 4 ≤ k) (c : ℝ) :
    Tendsto (fun u ↦ (k:ℝ)-2*c*scale k u) (𝓝[>] 0) (𝓝 (k:ℝ)) := by
  simpa using (tendsto_const_nhds (x := (k:ℝ))).sub ((scale_tiny hk).const_mul (2*c))

end PMix.Fixed
