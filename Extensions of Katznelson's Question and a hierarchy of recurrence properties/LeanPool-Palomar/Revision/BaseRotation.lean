module
public import Revision.Plane

/-! Irrationality, Haar normalization and uniqueness on the base. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Rotations Paper

theorem Total.first {a : Plane} (ha : Total a) :
    DenseRange (fun n : ℤ => n • a.1) :=
  by
    intro x
    refine MapsTo.closure ?_ continuous_fst (ha (x,0))
    rintro _ ⟨n,rfl⟩
    exact ⟨n,rfl⟩

theorem Total.distinct {a : Plane} (ha : Total a) :
    Injective fun n : ℕ => n • a.1 := by
  rw [injective_nsmul_iff_not_isOfFinAddOrder]
  exact addOrderOf_eq_zero_iff.mp
    (AddCircle.denseRange_zsmul_iff.mp ha.first)

def circleLaw : Measure Torus := Measure.addHaarMeasure (whole Torus)
instance : IsProbabilityMeasure circleLaw := ⟨Measure.addHaarMeasure_self (K₀:=whole Torus)⟩
instance : Measure.IsAddHaarMeasure circleLaw := by unfold circleLaw; infer_instance

theorem only {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [MetrizableSpace G] [CompactSpace G]
    {a : G} (hd : DenseRange (fun n : ℤ => n • a)) (μ : Measure G) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (fun x => a+x) μ μ) : μ = Measure.addHaarMeasure (whole G) := by
  let ν : ProbabilityMeasure G := ⟨μ,inferInstance⟩
  refine haar_eq hd ν ?_
  rw [← recover (byStep a), invariant_iff]
  have he : ((byStep a).homeo 1 : G → G) = fun x => a+x :=
    funext fun x => by change (1:ℤ) • a + _ = _; rw [one_zsmul]
  rw [he]
  exact hμ

end Katznelson.Square
end
