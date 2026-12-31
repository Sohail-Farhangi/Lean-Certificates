module

public import PCoeff.PowerPacking

/-! # Uniform codimension from exponential savings -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]


variable {c q L : ℝ}

theorem power_choice (hd : 2 ≤ d) (hc : 0 < c) (hq : q < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ambient d ∧ q < c^δ := by
  have hd' : 0 < ambient d := by
    unfold ambient
    exact_mod_cast (show 0 < d-1 by omega)
  have ht : Continuous (fun u : ℝ ↦ c^u) :=
    continuous_const.rpow continuous_id (fun _ ↦ Or.inl hc.ne')
  have hh : q < c^(0:ℝ) := by simpa using hq
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u < ambient d ∧ q < c^u := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd'),
      (ht.continuousWithinAt (s:=Ioi 0)).eventually (lt_mem_nhds hh)] with u h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  exact hu.exists

theorem power_dimension (hd : 2 ≤ d) (hc : c ∈ Ioo (0:ℝ) 1)
    (hq : q ∈ Ioo (0:ℝ) 1) (hL : 0 ≤ L) {δ : ℝ}
    (hδ : δ < ambient d) (he : q < c^δ)
    (h : ∀ n : ℕ, ∀ E : Finset (Space d), (E : Set _) ⊆ s → apart (c^n) E →
      (E.card:ℝ)*levels (c^n)*(2*c^n)^d ≤ L*q^n) :
    dimH s ≤ ENNReal.ofReal (ambient d - δ) := by
  have h₁ : ambient d - δ + δ + 1 = d := by
    rw [sub_add_cancel,ambient,Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
  have ht : Tendsto (fun n : ℕ ↦ 4*c^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2).const_mul 4
  refine Sheet.dimension (B:=L*4^(ambient d-δ)) (sub_nonneg.mpr hδ.le) ht fun n ↦
    Classical.choice (power_sheet (pow_pos hc.1 n) (sub_nonneg.mpr hδ.le) h₁ ?_)
  intro E hs hp
  refine (h n E hs hp).trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [← Real.rpow_natCast_mul hc.1.le,mul_comm,Real.rpow_mul hc.1.le,
    Real.rpow_natCast]
  exact pow_le_pow_left₀ hq.1.le he.le n

end Upper

end Radial

end PMix.Fixed
