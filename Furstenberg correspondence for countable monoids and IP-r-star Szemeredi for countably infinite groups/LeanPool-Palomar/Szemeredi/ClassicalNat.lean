module
public import Szemeredi.ClassicalNatLaw

/-! # Theorem 1.1. Furstenberg correspondence for natural upper density -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Classical Topology ENNReal

namespace Szemeredi

namespace ClassicalNat

theorem cylinder_clopen {A : Set Space} (ha : A ∈ Graph.cylinders ℤ Bool) : IsClopen A := by
  obtain ⟨s,D,_,rfl⟩ := ha
  rw [ofPred_forall]
  exact isClopen_iInter_of_finite fun i => (isClopen_discrete (D i)).preimage
    (continuous_apply i.val)

variable {p : Ultrafilter ℕ} (B : Set ℕ) (hp : (p : Filter ℕ) ≤ atTop)
include hp

theorem invariant :
    MeasurePreserving shift (law B p : Measure Space) (law B p : Measure Space) := by
  have hm : Measurable shift := (move_continuous 1).measurable
  have _ : IsProbabilityMeasure ((law B p : Measure Space).map shift) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,ext_of_generate_finite (Graph.cylinders ℤ Bool) Graph.cylinders_gen.generate
    Graph.cylinders_gen.pi ?_ (by simp)⟩
  intro A ha
  have hc := cylinder_clopen ha
  rw [Measure.map_apply hm hc.isClosed.measurableSet]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).mp (translated_real B hp hc)

theorem all_powers (n : ℤ) :
    MeasurePreserving ⇑(shift ^ n : Equiv.Perm Space) (law B p : Measure Space)
      (law B p : Measure Space) := by
  have ht := invariant B hp
  let e : Space ≃ᵐ Space :=
    { toEquiv := shift
      measurable_toFun := ht.measurable
      measurable_invFun := (move_continuous (-1)).measurable }
  have hi : MeasurePreserving ⇑(shift⁻¹ : Equiv.Perm Space) (law B p : Measure Space)
      (law B p : Measure Space) := MeasurePreserving.symm e ht
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact MeasurePreserving.id _
  | succ n ih =>
    rw [zpow_add_one]
    exact ih.comp ht
  | pred n ih =>
    rw [zpow_sub_one]
    exact ih.comp hi

theorem finite_pattern {I : Type*} [Finite I] (n : I → ℤ) :
    (law B p : Measure Space).real (⋂ i, (shift ^ n i : Equiv.Perm Space) ⁻¹' event) ≤
      upperDensity (⋂ i, subtract B (n i)) := by
  have hc : IsClopen (⋂ i, (shift ^ n i : Equiv.Perm Space) ⁻¹' event) := by
    simp only [shift_power]
    exact isClopen_iInter_of_finite fun i => event_clopen.preimage (move_continuous _)
  have ht := frequency_limit B hp hc
  rw [name_pattern] at ht
  rw [← ht.limsup_eq]
  exact limsup_le_limsup_of_le hp (cobounded _ _) (bounded _ _)

end ClassicalNat

open ClassicalNat

/-- One limit law witnesses all finite patterns, even when the upper
density of the original set is zero. -/
theorem classicalCorrespondence (B : Set ℕ) :
    ∃ μ : ProbabilityMeasure ClassicalNat.Space,
      MeasurePreserving ClassicalNat.shift (μ : Measure _) (μ : Measure _) ∧
      (∀ n : ℤ, MeasurePreserving ⇑(ClassicalNat.shift ^ n : Equiv.Perm ClassicalNat.Space)
        (μ : Measure _) (μ : Measure _)) ∧
      (μ : Measure _).real event = upperDensity B ∧
      ∀ (m : ℕ) (n : Fin m → ℤ),
        (μ : Measure _).real (⋂ j, (ClassicalNat.shift ^ n j : Equiv.Perm ClassicalNat.Space) ⁻¹'
          event) ≤ upperDensity (⋂ j, subtract B (n j)) := by
  obtain ⟨p,hp,he⟩ := selecting B
  have ht := frequency_limit B hp event_clopen
  rw [name_event] at ht
  exact ⟨ClassicalNat.law B p,invariant B hp,all_powers B hp,tendsto_nhds_unique ht he,
    fun _ n => finite_pattern B hp n⟩

/-- Theorem 1.1 with an invertible transformation, a positive clopen
event, and all signed integer powers, including repeated shifts. -/
theorem naturalFurstenberg (B : Set ℕ) (hB : 0 < upperDensity B) :
    ∃ (μ : ProbabilityMeasure (ℤ → Bool)) (T : Equiv.Perm (ℤ → Bool)) (A : Set (ℤ → Bool)),
      Continuous T ∧ Continuous T.symm ∧ MeasurePreserving T (μ : Measure _) (μ : Measure _) ∧
      MeasurableSet A ∧ IsClopen A ∧ 0 < (μ : Measure _).real A ∧
      (μ : Measure _).real A = upperDensity B ∧
      ∀ (m : ℕ) (n : Fin m → ℤ),
        (μ : Measure _).real (⋂ j, (T ^ n j : Equiv.Perm (ℤ → Bool)) ⁻¹' A) ≤
          upperDensity (⋂ j, subtract B (n j)) := by
  obtain ⟨μ,hμ,_,hm,hp⟩ := classicalCorrespondence B
  exact ⟨μ,ClassicalNat.shift,event,move_continuous 1,move_continuous (-1),hμ,
    event_clopen.isClosed.measurableSet,event_clopen,hm.symm ▸ hB,hm,hp⟩

end Szemeredi
