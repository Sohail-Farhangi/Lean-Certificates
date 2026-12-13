module
public import Szemeredi.Punctured

/-! # Finite quantization of an observation of a finite family of seeds -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology

namespace Szemeredi.Seeds

variable {Ω J : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (m : J → MeasurableSpace Ω) (cg : ∀ j, @CountablyGenerated Ω (m j))

theorem quantize (hm : ∀ j, m j ≤ m₀) (X : Ω → Bool)
    (hX : Measurable[localField m univ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (Y : Ω → Bool), Measurable Y ∧ μ.real {x | Y x ≠ X x} ≤ ε ∧
      ∀ x y, y ∈ box m cg univ n x → Y y = Y x := by
  let E := X ⁻¹' {true}
  let F := E.indicator (1 : Ω → ℝ)
  let f := fun n => μ[F | filtration m cg hm univ n]
  have hE : MeasurableSet[localField m univ] E := hX (measurableSet_singleton _)
  have hF : Integrable F μ :=
    (integrable_const (1 : ℝ)).indicator (localField_le m hm _ _ hE)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    apply hF.tendsto_ae_condExp
    rw [filtration_full m cg hm univ]
    exact stronglyMeasurable_const.indicator hE
  have hm' : ∀ n, Measurable (f n) := fun n =>
    stronglyMeasurable_condExp.measurable.mono ((filtration m cg hm univ).le n) le_rfl
  have ht' := tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_of_tendsto_ae (f := f) (fun n => (hm' n).aestronglyMeasurable) ht)
    (1/2) (by norm_num)
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  let Y := fun x => if (1/2 : ℝ) ≤ f n x then true else false
  refine ⟨n, Y, Measurable.ite (measurableSet_le measurable_const (hm' n))
    measurable_const measurable_const, ?_, ?_⟩
  · refine le_trans (measureReal_mono ?_) hn.le
    intro x hx
    change Y x ≠ X x at hx
    change (1/2 : ℝ) ≤ dist (f n x) (F x)
    rw [Real.dist_eq]
    cases h : X x
    · have hh : (1/2 : ℝ) ≤ f n x := by
        by_contra hb
        exact hx (by rw [h]; exact ite_eq_right hb)
      simpa [F, E, h] using hh.trans (le_abs_self (f n x))
    · have hh : f n x < (1/2 : ℝ) := by
        by_contra! hb
        exact hx (by rw [h]; exact ite_eq_left hb)
      have hv : F x = 1 := by simp [F, E, h]
      rw [hv]
      exact le_trans (by linarith : (1/2 : ℝ) ≤ -(f n x - 1)) (neg_le_abs _)
  · intro x y hy
    have he : f n y = f n x := eq_of_box m cg hy
      (show Measurable[filtration m cg hm univ n] (f n) from
        stronglyMeasurable_condExp.measurable)
    simp only [Y, he]

end Szemeredi.Seeds
