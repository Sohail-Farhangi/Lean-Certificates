module
public import Palomar.Challenge
public import Mixing.EventMixing
public import Witness.Singular

/-! The spectral conclusion applied to an arbitrary system satisfying the
ordinary positive-time, measurable-event definition of strong mixing. -/
@[expose] public section
noncomputable section
namespace Witness
open Mixing MeasureTheory Filter Set
open scoped Topology

theorem two_ends {p : ZZ → Prop} (hf : ∀ᶠ n in atTop, p (atTime n))
    (hb : ∀ᶠ n in atTop, p (atTime n)⁻¹) : ∀ᶠ g in cofinite, p g := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hf
  obtain ⟨b,hh⟩ := eventually_atTop.mp hb
  apply mem_cofinite.mpr
  refine (((finite_lt_nat a).image atTime).union
    ((finite_lt_nat b).image (fun n => (atTime n)⁻¹))).subset ?_
  intro g hg
  change ¬ p g at hg
  obtain ⟨z,rfl⟩ := (Multiplicative.ofAdd (α := ℤ)).surjective g
  cases z with
  | ofNat n => exact Or.inl ⟨n,lt_of_not_ge (fun h => hg (ha n h)),rfl⟩
  | negSucc n => exact Or.inr ⟨n+1,lt_of_not_ge (fun h => hg (hh (n+1) h)),rfl⟩

universe u v
variable {X : Type u} [MeasurableSpace X] {Y : Type v} [MeasurableSpace Y]
def MixingEvents (R : Dyn Y) : Prop :=
  ∀ A B : Set Y, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => R.measure.real (A ∩ advance R n ⁻¹' B)) atTop
      (𝓝 (R.measure.real A * R.measure.real B))

theorem negative_time (R : Dyn Y) {A B : Set Y} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (g : ZZ) :
    R.measure.real (A ∩ R.act g⁻¹ ⁻¹' B) = R.measure.real (B ∩ R.act g ⁻¹' A) := by
  rw [← (R.preserves g).measureReal_preimage
    (ha.inter (hb.preimage (R.preserves g⁻¹).measurable)).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,mem_inter_iff,undo,and_comm]

theorem MixingEvents.spectral {R : Dyn Y} (h : MixingEvents R) :
    IsStronglyMixing R.koopmanZeroRep := by
  apply (isStronglyMixing_iff_isUMixing_free _).mpr
  apply (R.isUMixing_iff_events _).mpr
  intro p hp A B ha hb
  suffices hs : Tendsto (fun g => R.measure.real (A ∩ R.act g ⁻¹' B)) cofinite
      (𝓝 (R.measure.real A * R.measure.real B)) from hs.mono_left hp
  intro s hs
  apply two_ends
  · exact h A B ha hb hs
  · rw [mul_comm] at hs
    filter_upwards [h B A hb ha hs] with n hn
    rw [negative_time R ha hb]
    exact hn

theorem Submission.Spectra.for_system {T : Dyn X} (h : Submission.Spectra.{u,v} T)
    {R : Dyn Y} (hr : MixingEvents R) :
    ∀ μ ∈ maximalSpectralType T.koopmanZeroRep,
      ∀ ν ∈ maximalSpectralType R.koopmanZeroRep, μ ⟂ₘ ν :=
  (h.2 R.koopmanZeroRep hr.spectral).1

/-- In particular both maximal types are inhabited for any countably
generated comparison system satisfying the usual mixing condition. -/
theorem Submission.Spectra.representatives {T : Dyn X} (h : Submission.Spectra.{u,v} T)
    [MeasurableSpace.CountablyGenerated Y] {R : Dyn Y} (hr : MixingEvents R) :
    ∃ μ ∈ maximalSpectralType T.koopmanZeroRep,
      ∃ ν ∈ maximalSpectralType R.koopmanZeroRep, μ ⟂ₘ ν := by
  have _ : IsProbabilityMeasure R.measure := R.probability
  have _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (Lp ℂ 2 R.measure) := inferInstance
  have _ : SecondCountableTopology (meanZero R.measure) := inferInstance
  obtain ⟨μ,hμ⟩ := h.1
  obtain ⟨ν,hν⟩ := maximalSpectralType_nonempty R.koopmanZeroRep
  exact ⟨μ,hμ,ν,hν,h.for_system hr μ hμ ν hν⟩

end Witness
