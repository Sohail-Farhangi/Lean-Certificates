module
public import IET.PaperPartition

/-! # Reading the spectral consequences directly on vectors -/

@[expose] public section
namespace IET
open MeasureTheory Set Filter Mixing TopologicalSpace
open scoped InnerProductSpace ENNReal

universe u
variable {a b : ℝ} {μ : Measure ℝ} {T : ℝ → ℝ}

/-- The reference to maximal type does not quantify over an empty class. -/
theorem has_maximal (h : IntervalModel a b μ T) :
    letI := h.prob
    (maximalSpectralType (action h.unitary)).Nonempty := by
  let _ := h.prob
  let _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp ℂ 2 μ) := by infer_instance
  exact maximalSpectralType_nonempty _

/-- There is no centering condition on the interval-exchange vector.
Only the mixing vector is required to have mean zero. -/
def VectorDisjoint (h : IntervalModel a b μ T) : Prop :=
  ∀ (f : Lp ℂ 2 μ) (X : Type u) [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] (S : X → X) (hS : MeasurePreserving S ρ ρ),
    StrongMixingSets S ρ → ∀ g : Lp ℂ 2 ρ, (∫ x, g x ∂ρ) = 0 →
    ∀ ν η : Measure Frequency, IsFiniteMeasure ν → IsFiniteMeasure η →
      (∀ n : ℕ, spectralFourier ν (Multiplicative.ofAdd (n : ℤ)) =
        ⟪f, (pull h.preserves ^ n) f⟫_ℂ) →
      (∀ n : ℕ, spectralFourier η (Multiplicative.ofAdd (n : ℤ)) =
        ⟪g, (pull hS ^ n) g⟫_ℂ) → ν ⟂ₘ η

theorem Conclusions.vectors {h : IntervalModel a b μ T} (hc : Conclusions.{u} h) :
    VectorDisjoint.{u} h := by
  intro f X m ρ hρ S hS hm g hg ν η hν hη hv he
  exact hm.disjoint hS hg (noDecay_iff_positiveLimsup.mpr hc.1) f hv he

end IET
