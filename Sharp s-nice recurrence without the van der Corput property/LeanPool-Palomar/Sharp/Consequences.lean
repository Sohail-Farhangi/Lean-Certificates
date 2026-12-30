module

public import Sharp.Nested
public import Sharp.Limsup

/-! # Consequences in the introduction and the forward-image formulation -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace Sharp

def Strong (R : Set ℕ) : Prop :=
  R.Infinite ∧
    ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y), MeasurePreserving T ν ν →
        ∀ A : Set Y, MeasurableSet A → 0 < ν.real A → 0 < forwardLimsup R ν T A

theorem Nice.strong {R : Set ℕ} {s : ℝ} (h : Nice R s) : Strong R := by
  refine ⟨Nice.infinite h,?_⟩
  intro _ _ _ μ _ T hT A hA hp
  exact (Real.rpow_pos_of_pos hp s).trans_le ((nice_iff_image.mp h).2 μ T hT A hA hp)

theorem beta_alt {s : ℝ} (hs : 2 < s) :
    beta s = 1/2 - 1/(2*(s-1)) := by
  have hn : 0 < s-1 := by linarith
  unfold beta
  field_simp
  ring

theorem forrest {η : ℝ} (hη : 0 < η) :
    ∃ R : Set ℕ, 0 ∉ R ∧ ImageNice R (2+η) ∧ ¬ ImageNice R 2 ∧ ¬ VdC R := by
  have h : 2 < 2 + η := lt_add_of_pos_right _ hη
  obtain ⟨R,hR,ht,hv,_⟩ := sharp_nice h
  exact ⟨R,hR,nice_iff_image.mp ((ht _).mpr le_rfl),
    fun h' => h.not_ge ((ht _).mp (nice_iff_image.mpr h')),hv⟩

theorem mountakis {b : ℝ} (hb : b < 1/2) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Strong R ∧ ∃ μ : ProbabilityMeasure Torus,
      SymmetricLaw μ.toMeasure ∧ (∀ r ∈ R, hat μ r = 0) ∧ b < μ.toMeasure.real {0} := by
  have hd : 0 < 1 - 2*b := by linarith
  let s := 2 + 1/(1-2*b)
  have hs : 2 < s := lt_add_of_pos_right _ (by positivity)
  obtain ⟨R,hR,ht,_,μ,hsym,hz,hm⟩ := sharp_nice hs
  refine ⟨R,hR,Nice.strong ((ht _).mpr le_rfl),μ,hsym,hz,?_⟩
  rw [hm,beta,lt_div_iff₀ (by linarith : 0 < 2*(s-1))]
  have e : (1-2*b) * (s-2) = 1 := by
    unfold s
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem nested_image :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → 0 ∉ R s ∧ (∀ t : ℝ, ImageNice (R s) t ↔ s ≤ t) ∧
      ¬ VdC (R s) ∧ ∃ σ : ProbabilityMeasure Torus, SymmetricLaw σ.toMeasure ∧
        (∀ r ∈ R s, hat σ r = 0) ∧ σ.toMeasure.real {0} = (s-2)/(2*(s-1))) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by
  obtain ⟨R,hR,h⟩ := nested_main
  refine ⟨R,?_,h⟩
  intro s hs
  obtain ⟨hz,ht,hv,he⟩ := hR s hs
  exact ⟨hz,fun t => nice_iff_image.symm.trans (ht t),hv,he⟩

end Sharp
