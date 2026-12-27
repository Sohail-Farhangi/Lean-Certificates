module
public import Revision.YQEvent

/-! Approximation in measure suffices for testing a bounded function against events. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ]
theorem small (x : B μ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ s : Set Ω, μ s < δ → ‖∫ z in s, x.rep z ∂μ‖ < ε := by
  obtain ⟨c,hc⟩ := x.bound
  let d := |c|+1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨ENNReal.ofReal (ε/d),ENNReal.ofReal_pos.mpr (div_pos he hd),fun s hs => ?_⟩
  have hh : μ.real s < ε/d :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hs |>.trans_eq
      (ENNReal.toReal_ofReal (div_pos he hd).le)
  exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ s)
    (fun z _ => (hc z).trans ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)))).trans_lt
      ((lt_div_iff₀' hd).mp hh)

theorem approximate (x : B μ) (s : Set Ω) (hs : MeasurableSet s)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ t : Set Ω, MeasurableSet t ∧ μ (s \ t) < δ ∧
      μ (t \ s) < δ ∧ ∫ z in t, x.rep z ∂μ = 0) : ∫ z in s, x.rep z ∂μ = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨δ,hd,ht⟩ := small x (half_pos hp)
  obtain ⟨t,hm,h₁,h₂,hz⟩ := h δ hd
  have ha : s \ t = s \ (s ∩ t) := by grind
  have hb : t \ s = t \ (s ∩ t) := by grind
  have hx := ht _ h₁
  have hy := ht _ h₂
  rw [ha,setIntegral_sdiff (hs.inter hm) x.int.integrableOn Set.inter_subset_left] at hx
  rw [hb,setIntegral_sdiff (hs.inter hm) x.int.integrableOn Set.inter_subset_right,hz,
    zero_sub,norm_neg] at hy
  exact (not_lt_of_ge (norm_le_norm_sub_add (∫ z in s, x.rep z ∂μ)
    (∫ z in s ∩ t, x.rep z ∂μ))) (by linarith)

end Katznelson.Lifting.Fibres
end
