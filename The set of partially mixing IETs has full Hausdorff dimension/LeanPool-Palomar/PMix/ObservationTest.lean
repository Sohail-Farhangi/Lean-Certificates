module

public import PMix.VariationPair

/-! # Countably many observations determining a finite measure -/
@[expose] public section
noncomputable section
namespace PMix.Observation
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology

variable {Y : Type*} [mY : MeasurableSpace Y] [CountablyGenerated Y]

def test (Y : Type*) [MeasurableSpace Y] [CountablyGenerated Y] (I : Finset ℕ) : Set Y :=
  ⋂ i ∈ I, natGeneratingSequence Y i

theorem test_meas (I : Finset ℕ) : MeasurableSet (test Y I) :=
  MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_natGeneratingSequence i

theorem test_pi : IsPiSystem (range (test Y)) := by
  rintro _ ⟨I,rfl⟩ _ ⟨J,rfl⟩ _
  refine ⟨I ∪ J,?_⟩
  ext x
  simp [test,forall_and,or_imp]

theorem generate : mY = generateFrom (range (test Y)) := by
  apply le_antisymm
  · refine (generateFrom_natGeneratingSequence Y).ge.trans (generateFrom_mono ?_)
    rintro _ ⟨i,rfl⟩
    exact ⟨{i},by simp [test]⟩
  refine generateFrom_le ?_
  rintro _ ⟨I,rfl⟩
  exact test_meas I

theorem test_ext {ν σ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (h : ∀ I, ν.real (test Y I) = σ.real (test Y I)) : ν = σ := by
  have he (I : Finset ℕ) : ν (test Y I) = σ (test Y I) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h I)
  refine ext_of_generate_finite _ generate test_pi ?_ ?_
  · rintro _ ⟨I,rfl⟩
    exact he I
  simpa [test] using he ∅

end PMix.Observation
