module

public import IET.StripTest
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # A countable set of translates separates the two Lebesgue components -/

@[expose] public section
open MeasureTheory Filter Set Mixing
open scoped Topology Mixing

namespace IET.Strip

variable {G : Type*} [CommGroup G]
variable {ν ξ η : Measure (DiscreteDual G)}

theorem common_test [Countable G] [ν.IsMulLeftInvariant] (hac : ξ ≪ ν) (hs : η ⟂ₘ ν)
    (ψ : ℤ → DiscreteDual G) :
    ∃ s : Set (DiscreteDual G), MeasurableSet s ∧
      ∀ n, (∀ᵐ x ∂ξ, ψ n * x ∈ s) ∧ (∀ᵐ x ∂η, ψ n * x ∉ s) := by
  obtain ⟨b, hb, hl, hn⟩ := hs
  let s := ⋂ n, (fun x => (ψ n)⁻¹ * x) ⁻¹' b
  have hms : MeasurableSet s := MeasurableSet.iInter fun n =>
    hb.preimage (measurable_const.mul measurable_id)
  have hmem : ∀ᵐ x ∂ν, x ∈ b := hn
  have hfull : ∀ᵐ x ∂ν, x ∈ s := by
    simp only [s, mem_iInter, mem_preimage, ae_all_iff]
    exact fun n => (measurePreserving_mul_left ν (ψ n)⁻¹).quasiMeasurePreserving.ae hmem
  refine ⟨s, hms, fun n => ⟨hac.ae_le ((measurePreserving_mul_left ν (ψ n)).quasiMeasurePreserving.ae
    hfull), ?_⟩⟩
  have hout : ∀ᵐ x ∂η, x ∉ b := by rw [ae_iff]; simp only [not_not]; exact hl
  filter_upwards [hout] with x hx
  intro he
  have hx' := mem_iInter.mp he n
  exact hx (by simpa using hx')

variable [Countable G] [IsFiniteMeasure ξ] [IsFiniteMeasure η]

theorem average [ν.IsMulLeftInvariant] (hac : ξ ≪ ν) (hs : η ⟂ₘ ν)
    (m : Measure ℤ) [IsProbabilityMeasure m] (ψ : ℤ → DiscreteDual G)
    (f : DiscreteDual G → ℂ) (hξ : Integrable f ξ) (hη : Integrable f η)
    (hk : ∀ g : G, (∫ n, dualCharacters g (ψ n) ∂m) *
      (∫ x, f x * dualCharacters g x ∂(ξ + η)) = 0) :
    ∫ x, f x ∂ξ = 0 := by
  obtain ⟨s, hms, he⟩ := common_test hac hs ψ
  let S : ℤ × DiscreteDual G → DiscreteDual G := fun p => ψ p.1 * p.2
  have hS : Measurable S :=
    ((measurable_of_countable ψ).comp measurable_fst).mul measurable_snd
  have hf := hξ.add_measure hη
  have hc (g : G) :
      (∫ p, f p.2 * dualCharacters g (S p) ∂(m.prod (ξ + η))) = 0 := by
    rw [← hk g, ← integral_prod_mul]
    apply integral_congr_ae
    refine .of_forall fun p => ?_
    let _ : TopologicalSpace G := ⊥
    change f p.2 * (((ψ p.1) g * p.2 g : Circle) : ℂ) =
      (ψ p.1 g : ℂ) * (f p.2 * (p.2 g : ℂ))
    rw [Circle.coe_mul]
    ring
  have ht := integral_pull_zero (hf.comp_snd m) hS hc hms
  let w := s.indicator (fun _ => (1 : ℂ))
  have hw : Measurable w := measurable_const.indicator hms
  have hi : Integrable (fun p => f p.2 * w (S p)) (m.prod (ξ + η)) :=
    (hf.comp_snd m).mul_bdd (hw.comp hS).aestronglyMeasurable (c := 1)
      (.of_forall fun p => by by_cases h : S p ∈ s <;> simp [w, h])
  rw [integral_prod _ hi] at ht
  have hl (n : ℤ) : (∫ x, f x * w (S (n, x)) ∂(ξ + η)) = ∫ x, f x ∂ξ := by
    have h₁ : (fun x => f x * w (S (n, x))) =ᵐ[ξ] f := by
      filter_upwards [(he n).1] with x hx
      simp [w, S, hx]
    have h₂ : (fun x => f x * w (S (n, x))) =ᵐ[η] fun _ => (0 : ℂ) := by
      filter_upwards [(he n).2] with x hx
      simp [w, S, hx]
    rw [integral_add_measure (hξ.congr h₁.symm) ((integrable_const _).congr h₂.symm),
      integral_congr_ae h₁, integral_congr_ae h₂, integral_zero, add_zero]
  change (∫ n, ∫ x, f x * w (S (n, x)) ∂(ξ + η) ∂m) = 0 at ht
  simpa only [hl, integral_const, probReal_univ, one_smul] using ht

end IET.Strip
