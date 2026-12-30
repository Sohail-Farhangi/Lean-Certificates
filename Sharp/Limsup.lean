module

public import Sharp.Recurrence
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # The limsup over forward images in Definition 1.1 -/

@[expose] public section

noncomputable section
open MeasureTheory Filter

namespace Sharp

open scoped Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem forward_corr (T : X ≃ᵐ X) (h : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    corr μ A ((T : X → X)^[r]) = μ.real (A ∩ (T : X → X)^[r] '' A) := by
  have hm : MeasurableSet ((T : X → X)^[r] '' A) := by
    induction r with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact T.measurableSet_image.mpr ih
  rw [← (h.iterate r).measureReal_preimage (hA.inter hm).nullMeasurableSet,
    Set.preimage_inter,(T.injective.iterate r).preimage_image,Set.inter_comm]
  rfl

def forwardLimsup (R : Set ℕ) (μ : Measure X) (T : X ≃ᵐ X) (A : Set X) :=
  limsup (fun r => μ.real (A ∩ (T : X → X)^[r] '' A)) (atTop ⊓ 𝓟 R)

def ImageNice (R : Set ℕ) (s : ℝ) : Prop :=
  R.Infinite ∧
    ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y), MeasurePreserving T ν ν →
        ∀ A : Set Y, MeasurableSet A → 0 < ν.real A →
          ν.real A ^ s ≤ forwardLimsup R ν T A

variable {R : Set ℕ} {s : ℝ}

theorem Nice.infinite (hn : Nice R s) : R.Infinite := by
  let ν := Measure.dirac (0:ℝ)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hm : MeasurePreserving (MeasurableEquiv.refl ℝ) ν ν := MeasurePreserving.id ν
  have h := hn ν (MeasurableEquiv.refl ℝ) hm Set.univ MeasurableSet.univ (by simp)
  intro hf
  obtain ⟨r,hr,e,_⟩ := h 0 (by simp) R hf
  exact e hr

theorem nice_iff_image : Nice R s ↔ ImageNice R s := by
  constructor
  · intro h
    refine ⟨Nice.infinite h,?_⟩
    intro Y m b ν p T hT A hA ha
    have he := (returns_iff R _ (fun _ => measureReal_nonneg)
      (fun _ => prob_le_one _)).mp (h ν T hT A hA ha)
    simpa only [show ∀ r : ℕ, ν.real (A ∩ (T : Y → Y)^[r] ⁻¹' A) =
      ν.real (A ∩ (T : Y → Y)^[r] '' A) from forward_corr T hT hA,Nat.cofinite_eq_atTop,forwardLimsup] using he.2
  · rintro ⟨hi,h⟩ Y m b ν p T hT A hA ha
    apply (returns_iff R _ (fun _ => measureReal_nonneg) (fun _ => prob_le_one _)).mpr
    refine ⟨hi.cofinite_inf_principal_neBot,?_⟩
    simp only [show ∀ r : ℕ, ν.real (A ∩ (T : Y → Y)^[r] ⁻¹' A) =
      ν.real (A ∩ (T : Y → Y)^[r] '' A) from forward_corr T hT hA,Nat.cofinite_eq_atTop]
    exact h ν T hT A hA ha

end Sharp
