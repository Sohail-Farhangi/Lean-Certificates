module

public import PMix.Graph
public import PMix.CorrAdd
public import Mathlib.MeasureTheory.Measure.Regular

/-! # Weak convergence with fixed marginals implies rectangular convergence

Portmanteau gives a strict eventual lower bound for each open rectangle.
On replacing a measurable test by an open superset, the correlation error
is bounded uniformly by the sum of the two marginal errors. A complement
in the second coordinate supplies the other inequality.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PMix

def rectMass (ρ : CouplingSpace) (A B : Set ℝ) : ℝ :=
  (ρ : Measure (ℝ × ℝ)).real (A ×ˢ B)

variable {T : ℝ → ℝ} {ρ : CouplingSpace} {p : ℕ → ℕ} {A B U V : Set ℝ}

theorem FixedMarginals.rect_add_compl (h : FixedMarginals ρ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    rectMass ρ A B + rectMass ρ A Bᶜ = μ.real A := by
  have hf : MeasurePreserving Prod.fst (ρ : Measure (ℝ × ℝ)) μ :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure h.1⟩
  exact (measureReal_inter_add_sdiff (μ := (ρ : Measure (ℝ × ℝ))) (s := Prod.fst ⁻¹' A)
    (hB.preimage measurable_snd)).trans (hf.measureReal_preimage hA.nullMeasurableSet)

theorem graph_open_rectangle (hT : Measurable T)
    (hl : Tendsto (fun j ↦ graph T (p j)) atTop (𝓝 ρ))
    (hU : IsOpen U) (hV : IsOpen V) {b : ℝ} (hb : b < rectMass ρ U V) :
    ∀ᶠ j in atTop, b < corr T U V (p j) := by
  rcases lt_or_ge b 0 with hneg | hnn
  · exact .of_forall fun _ ↦ hneg.trans_le (corr_nonneg _ _ _ _)
  have hlt := (ENNReal.ofReal_lt_iff_lt_toReal hnn (measure_ne_top _ _)).mpr hb
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hl (hU.prod hV)
  filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hlim)] with j hj
  rw [← graph_rect hT _ hU.measurableSet hV.measurableSet]
  exact (ENNReal.ofReal_lt_iff_lt_toReal hnn (measure_ne_top _ _)).mp hj

/-- The approximation error is independent of n. -/
theorem corr_superset_bound (hT : MeasurePreserving T μ μ) (n : ℕ)
    (hB : MeasurableSet B) (hV : MeasurableSet V) :
    corr T U V n ≤ corr T A B n + μ.real (U \ A) + μ.real (V \ B) := by
  have hi : U ∩ T^[n] ⁻¹' V ⊆
      ((A ∩ T^[n] ⁻¹' B) ∪ (U \ A)) ∪ T^[n] ⁻¹' (V \ B) := by
    rintro x ⟨hx, hy⟩
    by_cases h : T^[n] x ∈ B
    · by_cases h' : x ∈ A
      · exact .inl (.inl ⟨h',h⟩)
      exact .inl (.inr ⟨hx,h'⟩)
    exact .inr ⟨hy,h⟩
  have hh := (measureReal_mono (μ := μ) hi).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  rw [(hT.iterate n).measureReal_preimage (hV.diff hB).nullMeasurableSet] at hh
  exact hh

theorem graph_rect_eventually (hT : MeasurePreserving T μ μ)
    (hl : Tendsto (fun j ↦ graph T (p j)) atTop (𝓝 ρ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) {b : ℝ} (hb : b < rectMass ρ A B) :
    ∀ᶠ j in atTop, b < corr T A B (p j) := by
  let e := (rectMass ρ A B - b) / 3
  have he : 0 < e := by dsimp [e]; linarith
  have he' := (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨U,hAU,hU,_,hu⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨V,hBV,hV,_,hv⟩ := hB.exists_isOpen_sdiff_lt (measure_ne_top μ _) he'
  have h₁ : μ.real (U \ A) < e := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp hu
  have h₂ : μ.real (V \ B) < e := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top μ _)).mp hv
  have hcmp : rectMass ρ A B ≤ rectMass ρ U V :=
    measureReal_mono (prod_mono hAU hBV)
  have hc : b + e + e < rectMass ρ U V := by
    dsimp [e]
    linarith
  filter_upwards [graph_open_rectangle hT.measurable hl hU hV hc] with j hj
  have hsub := corr_superset_bound (U := U) (A := A) hT (p j) hB hV.measurableSet
  linarith only [h₁, h₂, hj, hsub]

theorem graph_tendsto_rect (hT : MeasurePreserving T μ μ)
    (hp : Tendsto p atTop atTop) (hl : Tendsto (fun j ↦ graph T (p j)) atTop (𝓝 ρ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun j ↦ corr T A B (p j)) atTop (𝓝 (rectMass ρ A B)) := by
  have hm := GraphLimit.marginals (T := T) (ρ := ρ) ⟨p,hp,hl⟩ hT
  apply tendsto_order.mpr
  refine ⟨fun _ h ↦ graph_rect_eventually hT hl hA hB h, ?_⟩
  intro b hb
  have h : μ.real A - b < rectMass ρ A Bᶜ := by
    linarith only [hb, hm.rect_add_compl hA hB]
  filter_upwards [graph_rect_eventually hT hl hA hB.compl h] with j hj
  linarith only [hj, corr_add_compl hT.measurable hA hB (p j)]

end PMix
