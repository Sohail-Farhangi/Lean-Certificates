module

public import PMix.ReadComponents

/-! # On a nondiagonal component every height offset has zero mass -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {g : X → U.states ω} {p : X → Graph}

variable {A} {u : U.states ω} {ν : Measure (A.Frame u).Pair}
namespace Joining
variable (J : A.Joining u ν)
include J

theorem no_offsets (hne : ¬ ∀ᵐ p ∂ν, p.1 = p.2) {Z : Set ℝ} (hZ : Z.Countable) :
    ∀ᵐ p ∂ν, (A.Frame u).dy p ∉ Z := by
  by_contra h
  obtain ⟨D,hD,hd⟩ := (A.Frame u).heights_from_hit J.erg hZ h
  exact hne (J.rigid D hD hd)

theorem shared {ι : Type*} [Countable ι] {f : (A.Frame u).Points → ℝ}
    (tag : Sectors.Strip u.val.1.1 → ι) (G : ι → ℝ → ℝ)
    (hs : ∀ p, f p = G (tag p.val.1) p.val.2) (hf : Measurable f)
    (hc : ∀ᵐ x ∂(A.Frame u).area, Continuous (fun t ↦ f ((A.Frame u).V.move t x)))
    (hn : ¬ ∃ c, ∀ᵐ x ∂(A.Frame u).area, f x = c)
    (he : ∀ᵐ p ∂ν, f p.1 = f p.2) : ∀ᵐ p ∂ν, p.1 = p.2 := by
  have h₁ := hc
  have h₂ := hc
  rw [← J.first] at h₁ hn
  rw [← J.second] at h₂
  have hv := (ae_of_ae_map measurable_fst.aemeasurable h₁).and
    (ae_of_ae_map measurable_snd.aemeasurable h₂)
  have hu : ¬ ∃ c, ∀ᵐ p ∂ν, f p.1 = c := by
    rintro ⟨c,hc'⟩
    exact hn ⟨c,(ae_map_iff measurable_fst.aemeasurable
      (hf (measurableSet_singleton c))).mpr hc'⟩
  obtain ⟨Z,hZ,hz⟩ := (A.Frame u).strip_offsets J.erg J.vert tag G hs hf hv hu he
  exact J.rigid Z hZ hz

end Joining

end Admitted
end PMix.Reversal.Atlas
