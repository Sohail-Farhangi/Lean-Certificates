module

public import IET.Cover
public import IET.Endomorphism
public import IET.DiscreteSigned
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Precise statement of Theorem A and the scope of the verified reductions

The signed statement is reduced to `OrdinaryAssertion`. This file does not
claim the latter; the final theorem here proves a commensurable special case
without that hypothesis.
-/

@[expose] public section

open MeasureTheory Filter Set Mixing TopologicalSpace
open scoped InnerProductSpace Topology Mixing

namespace IET

variable {a b : ℝ} {μ : Measure ℝ} {T : ℝ → ℝ}

noncomputable def IntervalModel.unitary (h : IntervalModel a b μ T) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (pull h.preserves) (by
    obtain ⟨R, hR, hi⟩ := h.inverse
    exact pull_surjective h.preserves hR hi)

theorem IntervalModel.unitary_eq (h : IntervalModel a b μ T) :
    h.unitary.toLinearIsometry = pull h.preserves := by ext; rfl

universe u

/-- All the conclusions, for the given interval model. The fourth clause
tests against *every* mean-zero vector in a strongly mixing system. It also
asserts existence and uniqueness of its spectral measure, using positive
Fourier coefficients, so that noninvertible mixing maps are included. -/
def Conclusions (h : IntervalModel a b μ T) : Prop :=
  letI := h.prob
  PositiveLimsup (pull h.preserves) ∧
  NoWeakDecay (pull h.preserves) ∧
  (∀ σ ∈ maximalSpectralType (action h.unitary),
    ∀ ν : Measure Frequency, IsFiniteMeasure ν → Rajchman ν → σ ⟂ₘ ν) ∧
  (∀ (X : Type u) [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
      (S : X → X) (hS : MeasurePreserving S ρ ρ), StrongMixingSets S ρ →
    ∀ g : Lp ℂ 2 ρ, (∫ x, g x ∂ρ) = 0 →
    ∃! ν : Measure Frequency, IsFiniteMeasure ν ∧
      (∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) =
        ⟪g, (pull hS ^ n) g⟫_ℂ) ∧
      ∀ σ ∈ maximalSpectralType (action h.unitary), σ ⟂ₘ ν) ∧
  ∀ σ ∈ maximalSpectralType (action h.unitary),
    ∀ ν : Measure Frequency, IsFiniteMeasure ν → ν.IsMulLeftInvariant → σ ⟂ₘ ν

theorem conclusions_of_noDecay (h : IntervalModel a b μ T) (hd : NoDecay (pull h.preserves)) :
    Conclusions.{u} h := by
  let _ : IsProbabilityMeasure μ := h.prob
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp ℂ 2 μ) := by infer_instance
  have hu : NoDecay h.unitary.toLinearIsometry := h.unitary_eq.symm ▸ hd
  refine ⟨noDecay_iff_positiveLimsup.mp hd, noDecay_iff_noWeakDecay.mp hd, ?_, ?_, ?_⟩
  · intro σ hσ ν hν hr
    exact maximal_singular h.unitary hu hσ hr
  · intro X m ρ hp S hS hm g hg
    obtain ⟨ν, ⟨hν, hr, he⟩, huniq⟩ := hm.existsUnique_rajchman hS hg
    refine ⟨ν, ⟨hν, he, fun σ hσ => maximal_singular _ hu hσ hr⟩, ?_⟩
    rintro ω ⟨hw, hw', _⟩
    exact huniq ω ⟨hw, hm.rajchman hS hg ω hw', hw'⟩
  · intro σ hσ ν hν hi
    exact purely_singular h.unitary hu hσ ν

def StatementA : Prop :=
  ∀ {s t : ℝ} {ρ : Measure ℝ} {S : ℝ → ℝ} (h : IntervalModel s t ρ S),
    Signed s t S → Conclusions.{u} h

theorem statementA_of_ordinary (ho : OrdinaryAssertion) : StatementA.{u} :=
  fun h hs => conclusions_of_noDecay h (signed_of_ordinary ho h hs)

theorem statementA_iff_ordinary : StatementA.{u} ↔ OrdinaryAssertion := by
  refine ⟨?_, statementA_of_ordinary⟩
  intro h a b μ T ht ho
  obtain ⟨F, hf, hl⟩ := ho
  have hs : Signed a b T := by
    refine ⟨∅, MeasurableSet.empty, F, hf, ?_⟩
    intro x hx hxf
    obtain ⟨d, hd⟩ := hl x hx hxf
    exact ⟨d, by simpa using hd⟩
  exact noDecay_iff_positiveLimsup.mpr (h ht hs).1

theorem commensurable (h : IntervalModel a b μ T) {c : ℝ} (hc : 0 < c)
    (hstep : ∀ᵐ x ∂μ, SignedLattice c x (T x)) : Conclusions.{u} h :=
  conclusions_of_noDecay h (noDecay_of_signedLattice hc h.preserves
    ((Cover.mem h).mono fun _ hx => Ioo_subset_Icc_self hx) hstep)

end IET
