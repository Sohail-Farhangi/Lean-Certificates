module

public import PMix.ProductBoxes

/-! # Partial mixing implies ergodicity of the square

An invariant partition would force all correlations between its two sides
to vanish. Approximate the two sides by boxes and apply the product estimate
along one graph subsequence; the approximation errors are uniform in time.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix

variable {T : ℝ → ℝ} {α : ℝ}

private theorem invariant_cmp {S : ℝ × ℝ → ℝ × ℝ} (hS : MeasurePreserving S (μ.prod μ) (μ.prod μ))
    {A U V : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hV : MeasurableSet V)
    (hi : S ⁻¹' A = A) (n : ℕ) :
    (μ.prod μ).real (U ∩ S^[n] ⁻¹' V) ≤
      (μ.prod μ).real (U \ Aᶜ) + (μ.prod μ).real (V \ A) := by
  have hn : S^[n] ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hi n
  have h : U ∩ S^[n] ⁻¹' V ⊆ (U \ Aᶜ) ∪ S^[n] ⁻¹' (V \ A) := by
    rintro x ⟨hx,hy⟩
    by_cases hz : x ∈ Aᶜ
    · refine .inr ⟨hy,?_⟩
      change x ∉ S^[n] ⁻¹' A
      rwa [hn]
    exact .inl ⟨hx,hz⟩
  have hl := (measureReal_mono (μ := μ.prod μ) h).trans (measureReal_union_le _ _)
  rwa [(hS.iterate n).measureReal_preimage (hV.diff hA).nullMeasurableSet] at hl


theorem PM.prod_ergodic (hpm : PM T α) (ha : 0 < α)
    (hT : MeasurePreserving T μ μ) : Ergodic (Prod.map T T) (μ.prod μ) := by
  apply Ergodic.of_preimage_eq (hT.prod hT)
  intro A hA hInv
  rw [eventuallyEmptyOrUniv_iff']
  simp only [ae_eq_empty, ae_eq_univ]
  by_contra! hn
  let m := (μ.prod μ).real Aᶜ
  let l := (μ.prod μ).real A
  have hm : 0 < m := lt_of_le_of_ne measureReal_nonneg
    (((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hn.2).symm)
  have hl : 0 < l := lt_of_le_of_ne measureReal_nonneg
    (((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hn.1).symm)
  let d := α^2 * (m/2) * (l/2)
  have hd : 0 < d := mul_pos (mul_pos (sq_pos_of_pos ha) (half_pos hm)) (half_pos hl)
  let ε := min (min (m/2) (l/2)) (d/4)
  have he : 0 < ε := lt_min (lt_min (half_pos hm) (half_pos hl)) (by positivity)
  obtain ⟨U,hU,hu,hu'⟩ := Boxes.approx (μ.prod μ) hA.compl he
  obtain ⟨V,hV,hv,hv'⟩ := Boxes.approx (μ.prod μ) hA he
  have hu₁ : m - (μ.prod μ).real U < m/2 :=
    ((le_measureReal_sdiff (measure_ne_top _ _)).trans_lt hu).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have hv₁ : l - (μ.prod μ).real V < l/2 :=
    ((le_measureReal_sdiff (measure_ne_top _ _)).trans_lt hv).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨ρ,_,_,⟨p,hp,ht⟩,_⟩ := graph_extract hT (p := id) tendsto_id
  obtain ⟨x,hx,hax⟩ := Boxes.product_bound hT hpm ha.le hp ht hU hV
  have hdx : d ≤ x := by
    apply le_trans _ hax
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hu₁]) (sq_nonneg _))
      (by linarith only [hv₁]) (half_pos hl).le (mul_nonneg (sq_nonneg _) measureReal_nonneg)
  have hxl := le_of_tendsto' hx fun j ↦
    invariant_cmp (U := U) (hT.prod hT) hA hV.measurable hInv (p j)
  have hsmall : ε ≤ d/4 := min_le_right _ _
  linarith only [hdx,hxl,hu',hv',hsmall,hd]

end PMix
