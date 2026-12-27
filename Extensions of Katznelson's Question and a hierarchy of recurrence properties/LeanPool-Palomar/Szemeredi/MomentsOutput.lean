module

public import Szemeredi.MomentsConcrete
public import Szemeredi.MomentsDensity

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

variable [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω → Pair J X}
  (hd : D.consistent ν)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))


/-! ## Arbitrary measurable output tests have the required graph approximations

The density argument is applied in the actual (possibly singular) joint
output distribution, using the π-system of boxes of entire faces. -/

variable [IsProbabilityMeasure μ]

omit mo [Semigroup S] [Fintype J] [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X] in
theorem split_box (j : J) (A : J → Set X) (ha : ∀ i, MeasurableSet (A i)) (z : Ω → Pair J X) :
    ∃ b : Box j X, (Prod.snd ∘ z) ⁻¹' box A =
      both z (Box.full j X) b ∩ newAt z j ⁻¹' A j := by
  classical
  let b : Box j X :=
    ⟨fun i => if i = j then univ else A i, fun i => by split <;> simp [ha], by simp⟩
  refine ⟨b, ?_⟩
  simp only [both, old, Box.full_box, preimage_univ, univ_inter]
  ext t
  simp only [mem_preimage,
    Function.comp_apply, box, mem_ofPred_eq, mem_inter_iff, newAt]
  constructor
  · intro h
    refine ⟨fun i => ?_, h j⟩
    by_cases hi : i = j <;> simp [b, hi, h]
  · rintro ⟨h, k⟩ i
    by_cases hi : i = j
    · subst i; exact k
    · simpa only [b, ite_eq_right hi] using h i

theorem output_box (j : J) (A : Set (Cell J X)) (ha : A ∈ Szemeredi.Graph.boxes J X) :
    (data hd hz j).OutputApprox (ind μ
      ((Szemeredi.Graph.boxes_gen.meas ha).preimage (measurable_snd.comp hz.measurable)) 1) := by
  obtain ⟨A, ha, rfl⟩ := ha
  obtain ⟨b, hb⟩ := split_box j A ha z
  let a := Box.full j X
  let t := tag μ D hz.measurable a b
  have ht : t ∈ (data hd hz j).tests := ⟨a, b, rfl⟩
  have h := (data hd hz j).approx_term (ind_bdd (μ := (D.marg j : Measure X)) (ha j) 1) t ht
  have h₁ : t.obs = ind μ (both_le hz.measurable _ (both_meas a b)) 1 := rfl
  rw [pull_ind, weight_ind _ _ _ h₁] at h
  exact (ind_congr μ ((Szemeredi.Graph.boxes_gen.meas (show box A ∈ Szemeredi.Graph.boxes J X from ⟨A, ha, rfl⟩)).preimage (measurable_snd.comp hz.measurable)) ((both_le hz.measurable _ (both_meas a b)).inter
    ((ha j).preimage (new_mp hd hz j).measurable)) hb).symm ▸ h

theorem output_approx (j : J) {f : H μ}
    (hf : AEStronglyMeasurable[MeasurableSpace.comap (Prod.snd ∘ z) inferInstance] f μ) :
    (data hd hz j).OutputApprox f := by
  exact (data hd hz j).approx_of_generator (measurable_snd.comp hz.measurable)
    Szemeredi.Graph.boxes_gen (output_box hd hz j) hf

end Szemeredi.Moments.Grid
