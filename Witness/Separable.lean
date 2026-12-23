module
public import Witness.Main
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Existence of maximal spectral measures, not just an implication
about putative representatives. No separability of a comparison
representation is needed for the vector version. -/
@[expose] public section
noncomputable section
namespace Witness
open Mixing MeasureTheory MeasurableSpace TopologicalSpace Filter
variable {X : Type*} [m : MeasurableSpace X]

theorem Clock.countablyGenerated (C : Clock X) : CountablyGenerated X := by
  classical
  let F := fun p : ℕ × Finset ℕ => C.read p.1 ⁻¹' (p.2 : Set ℕ)
  refine ⟨Set.range F, Set.countable_range _, le_antisymm ?_ ?_⟩
  · apply le_trans (le_of_eq C.generates)
    apply generateFrom_le
    rintro _ ⟨j,B,rfl⟩
    apply measurableSet_generateFrom
    refine ⟨(j,(Finset.range (C.P j)).filter (· ∈ B)),?_⟩
    ext x
    simp [F,C.bound j x]
  · apply generateFrom_le
    rintro _ ⟨p,rfl⟩
    exact (Set.to_countable (p.2 : Set ℕ)).measurableSet.preimage (C.measurable p.1)

theorem Clock.hasSpectralType (C : Clock X) (T : Dyn (X × ZMod 2)) :
    (maximalSpectralType T.koopmanZeroRep).Nonempty := by
  let _ := C.countablyGenerated
  have _ : CountablyGenerated (X × ZMod 2) := inferInstance
  have _ : IsProbabilityMeasure T.measure := T.probability
  have _ : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (Lp ℂ 2 T.measure) := inferInstance
  have _ : SecondCountableTopology (meanZero T.measure) := inferInstance
  exact maximalSpectralType_nonempty _

theorem Recurring.free {S : Set ℕ} (hr : Recurring S) :
    ∃ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p := by
  have _ := hr.times.neBot
  let p := Ultrafilter.of (Witness.times S)
  have hp : (p : Filter ZZ) ≤ Witness.times S := Ultrafilter.of_le _
  exact ⟨p,hp.trans inf_le_left,le_principal_iff.mp (hp.trans inf_le_right)⟩
end Witness
