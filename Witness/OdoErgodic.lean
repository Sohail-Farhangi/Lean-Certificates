module
public import Witness.OdoStrong
public import Mathlib.Dynamics.Ergodic.Ergodic
/-! Uniqueness of the invariant probability on the prescribed inverse limit. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X]

def UniqueLaw (T : Dyn X) : Prop :=
  ∀ (ν : Measure X), IsProbabilityMeasure ν → MeasurePreserving (T.act step) ν ν →
    ν = T.measure

def generator (T : Dyn X) : X ≃ᵐ X where
  toFun := T.act step
  invFun := T.act step⁻¹
  left_inv := undo T step
  right_inv x := by simpa using undo T step⁻¹ x
  measurable_toFun := (T.preserves step).measurable
  measurable_invFun := (T.preserves step⁻¹).measurable

theorem UniqueLaw.ergodic {T : Dyn X} (hu : UniqueLaw T) :
    Ergodic (T.act step) T.measure := by
  refine Ergodic.of_preimage_eq (T.preserves _) ?_
  intro s hs he
  rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ]
  by_cases hz : T.measure s = 0
  · exact Or.inl hz
  right
  have hp := (T.preserves step).restrict_preimage hs
  rw [he] at hp
  let ν := (T.measure s)⁻¹ • T.measure.restrict s
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
        univ_inter,ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]
  have heq := hu ν hν (hp.smul_measure _)
  rw [← heq]
  simp [ν,Measure.smul_apply,Measure.restrict_apply hs.compl]

theorem Clock.unique (C : Clock X) : UniqueLaw C.R := by
  classical
  intro ν hν hm
  change MeasurePreserving (generator C.R) ν ν at hm
  let D : Clock X := { C with R := ofMap ν (generator C.R) hm,
                               rotates := fun j x => by rw [ofMap_step]; exact C.rotates j x }
  have hpi : IsPiSystem (cylinders C.read) :=
    fun _ hs _ ht _ => C.exhausts.algebra.inter_mem hs ht
  refine ext_of_generate_finite _ C.exhausts.generates hpi ?_ (by simp)
  rintro _ ⟨j,B,rfl⟩
  let A := (Finset.range (C.P j)).filter (· ∈ B)
  have ha : A ⊆ Finset.range (C.P j) := Finset.filter_subset _ _
  have he : C.read j ⁻¹' B = C.read j ⁻¹' (A : Set ℕ) := by
    ext x; simp [A,C.bound j x]
  rw [he,← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  exact (D.mass j A ha).trans (C.mass j A ha).symm

end Witness
