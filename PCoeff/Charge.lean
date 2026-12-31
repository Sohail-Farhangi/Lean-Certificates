module

public import PCoeff.Delete

/-! # A charging argument for components with frequent bad letters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


theorem charging {s : ℕ → ℝ} {H d : ℝ} (hh : 0 < H) (hd : 0 ≤ d)
    (hs : ∀ n, 0 ≤ s n) (h0 : s 0 = 1)
    (h : ∀ n, d*s n ≤ H*(s n - s (n+1))) (n : ℕ) : (n:ℝ)*d*s n ≤ H := by
  have he : ∀ i : ℕ, s (i+1) ≤ s i :=
    fun i ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((mul_nonneg hd (hs i)).trans (h i)) hh)
  suffices (n:ℝ)*d*s n ≤ H*(1-s n) by nlinarith only [this, mul_nonneg hh.le (hs n)]
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h n,mul_le_mul_of_nonneg_left (he n) hd,
      mul_le_mul_of_nonneg_left (he n) (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hd)]

variable {G : Gauge ι} {L : ℝ → Window ι X}

theorem Volumes.charge (V : Volumes μ G L) (u : ℝ) (J : Set (Word ι 1))
    (hm : ∀ i, MeasurableSet (deleted (L u) J i)) (n : ℕ) :
    (n:ℝ)*(V.lo*G.mass J G.b)*μ.real (avoid (deleted (L u) J) n) ≤ V.hi := by
  refine charging V.pos' (mul_nonneg V.pos.le (G.mass_nn _ _)) (fun _ ↦ measureReal_nonneg)
    (by simp) ?_ n
  intro i
  obtain ⟨E,hE,he⟩ := first_hit (L u) J i
  have h := V.below u i 0 (keep J i)
  rw [kept] at h
  rw [decrement μ hm,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (G.mass_nn J G.b)).trans ?_
  refine (G.mass_lower (right_mem_Icc.mpr G.ab.le) hE).trans ((V.above u _ 0 E).trans ?_)
  exact mul_le_mul_of_nonneg_left (measureReal_mono he) V.pos'.le

end Rare
end PMix.Fixed
