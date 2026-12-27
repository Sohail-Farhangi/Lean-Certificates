module
public import Revision.MProcess
public import Revision.MFacts

/-! An explicit group-coordinate isomorphism gives the compact step required by the lifting theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open TopologicalSpace
variable {Z Y : Process}
    {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]
    {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]

theorem coordinate_step (he : Y.Ergodic) (e : Y.Y ≃ᵐ Z.Y × K)
    (hm : MeasurePreserving e Y.μ (Z.μ.prod ν)) (c : ℤ → Z.Y → K)
    (hc : ∀ t, Measurable (c t))
    (hd : ∀ t y, e (Y.R t y) = skew Z c t (e y)) : CompactStep Z Y := by
  have hs (t : ℤ) (z : Z.Y × K) : e.symm (skew Z c t z) = Y.R t (e.symm z) := by
    apply e.injective
    rw [hd,e.apply_symm_apply,e.apply_symm_apply]
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,ν,inferInstance,inferInstance,inferInstance,
    ⟨⟨c,hc,?_,?_,e.symm,hm.symm e,fun t => Eventually.of_forall (hs t)⟩⟩⟩
  · intro a b z
    have hh : skew Z c (a+b) (z,1) = skew Z c a (skew Z c b (z,1)) := by
      apply e.symm.injective
      rw [hs,hs,hs,Y.add]
    simpa only [skew,mul_one] using congrArg Prod.snd hh
  intro A B ha hb hA hB
  have hp (C : Set (Z.Y × K)) (h : MeasurableSet C) (h' : 0 < Z.μ.prod ν C) :
      Y.Pos (e ⁻¹' C) :=
    ⟨hm.measurable h,by rw [hm.measure_preimage h.nullMeasurableSet]; exact h'⟩
  obtain ⟨j,_,hj⟩ := he _ _ (hp _ ha hA) (hp _ hb hB)
  refine ⟨j,?_⟩
  rw [← hm.map_eq,Measure.map_apply hm.measurable]
  · simpa only [Set.preimage_inter,← Set.preimage_comp,show skew Z c j ∘ e = e ∘ Y.R j from
      (funext (hd j)).symm] using hj
  apply ha.inter
  have hf : Measurable (skew Z c j) := ((Z.mp j).measurable.comp measurable_fst).prodMk
    (((hc j).comp measurable_fst).mul measurable_snd)
  exact hf hb

end Katznelson.Lifting
end
