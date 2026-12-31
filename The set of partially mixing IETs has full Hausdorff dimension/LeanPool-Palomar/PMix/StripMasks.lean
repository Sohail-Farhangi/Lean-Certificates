module

public import PMix.StripApproach

/-! # Almost-everywhere validity for both marginals of the limiting chart -/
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
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


theorem no_height (a : ℝ) : ∀ᵐ p : Plane, p.2 ≠ a := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne a)

theorem inside_chart (u : U.states ω) :
    ∀ᵐ p ∂volume.restrict (domain u.val.1.1 u.val.1.2),
      p ∈ domain u.val.1.1 u.val.1.2 ∧ 0 < p.2 ∧ p.1 ∉ (A.layout u).field := by
  filter_upwards [ae_restrict_mem (domain_meas _ _),ae_restrict_of_ae (no_height 0),
    ae_restrict_of_ae (generic_plane (A.layout u).field 0)] with p hp he hh
  refine ⟨hp,?_,hh.1⟩
  obtain ⟨_,_,hy⟩ := hp
  exact hy.1.lt_of_ne he.symm

include A in
theorem tint_masks (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hj : Both u J)
    (I K : Fin (n+2)) (N : ℕ) (α β : ℝ) :
    Masks J b (tintNow U ω I K N α β) (tintLimit u I K N α β) := by
  refine ⟨fun _ ↦ tinted_mask (msampleY _) _ _ _ _ _ _ _,
    tinted_mask measurable_snd _ _ _ _ _ _ _,fun _ hp ↦ tinted_diag _ _ _ _ _ _ _ _ hp,?_⟩
  have hf := hj.fst.quasiMeasurePreserving
  filter_upwards [hf.ae (A.inside_chart u),hj.snd.quasiMeasurePreserving.ae (A.inside_chart u),
    hf.ae (ae_restrict_of_ae (no_height α)),hf.ae (ae_restrict_of_ae (no_height β))]
    with q hq hq' ha hc
  apply Weak.by_seq
  intro a hh z hz
  exact A.tint_sequence (b := b ∘ a) (hbig.comp hh) (hb.comp hh) hz hq.2.2 hq'.2.2 hq.2.1 ha hc

end Admitted
end PMix.Reversal.Atlas
