module

public import Sharp.BooleanProduct
public import Sharp.BooleanSkew

/-! # The Boolean Gaussian obstruction, with a common family of events for every lower exponent -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology

namespace Sharp

theorem boolean_covariance (ν : Measure BoolDual) [IsProbabilityMeasure ν] :
    Covariance (G := BoolGroup) (fun g => ∫ ω, chi g ω ∂ν) := by
  have hd := boolean_phases.dom (μ := ν) MeasurableSet.empty (by simp)
  have hc := hd.residual (b := 0) measureReal_nonneg zero_lt_one
  simpa only [show remainder (transReal (fun g ω => (chi g ω:ℂ)) ν) 0 =
      (fun g => ∫ ω, chi g ω ∂ν) by
    funext g
    simp [remainder,transReal,integral_complex_ofReal]] using hc

set_option maxHeartbeats 650000 in
theorem boolean_gaussian {s : ℝ} (hs : 2 < s) :
    ∃ (c : BoolGroup → ℝ) (ν : ProbabilityMeasure (BoolGroup → ℝ)),
      Covariance c ∧ Joint c ν.toMeasure ∧
      (∀ r ∈ boolFamily s, c r = -alpha s) ∧
      (∀ u ≥ 1, tailLower u ≤ ν.toMeasure.real (exceed u) ∧
        ∀ r ∈ boolFamily s, corr ν.toMeasure (exceed u) (shift r) ≤ tailUpper s u) ∧
      ∀ t : ℝ, 0 ≤ t → t < s →
        Tendsto (fun u => sSup ((fun r => corr ν.toMeasure (exceed u) (shift r) /
          ν.toMeasure.real (exceed u) ^ t) '' boolFamily s)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hχ⟩ := negative_boolean hs
  have hn : (boolFamily s).Nonempty := by
    have h := boolean_nice hs (signLaw σ) (signAction σ) Set.univ MeasurableSet.univ (by simp)
    obtain ⟨r,hr,_⟩ := h 0 (by simp) ∅ Set.finite_empty
    exact ⟨r,hr⟩
  have hc := boolean_covariance σ
  obtain ⟨ν,hν⟩ := hc.realize
  have hupp (u) (hu : 1 ≤ u) (r) (hr : r ∈ boolFamily s) :
      corr ν.toMeasure (exceed u) (shift r) ≤ tailUpper s u := by
    have h := hν.exceed_upper hc (hχ _ hr) (alpha_lt hs) hu
    rw [alpha_exp hs] at h
    exact h
  refine ⟨_,ν,hc,hν,hχ,fun u hu => ⟨hν.exceed_lower hc hu,hupp u hu⟩,?_⟩
  intro t ht hts
  exact tail_sup_limit hn (fun u => ν.toMeasure.real (exceed u))
    (fun u r => corr ν.toMeasure (exceed u) (shift r)) (fun _ hu => hν.exceed_lower hc hu)
    (fun u hu r hr => ⟨measureReal_nonneg,hupp u hu r hr⟩) ht hts

end Sharp
