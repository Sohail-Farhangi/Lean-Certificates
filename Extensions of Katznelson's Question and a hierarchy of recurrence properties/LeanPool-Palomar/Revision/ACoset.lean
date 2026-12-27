module
public import Revision.ADetect
public import Revision.AInvariant

/-! A coset with the same law cannot be disjoint. This yields the simultaneous recurrence condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open UnitAddTorus
variable {d : Type} [Fintype d]
open Rotations

theorem contained (H : AddSubgroup (UnitAddTorus d)) [CompactSpace H] (x : UnitAddTorus d)
    (hd : ∀ m, (∀ a : H, mFourier m a.val = 1) → mFourier m x = 1) :
    x ∈ H := by
  let μ := Measure.addHaarMeasure (whole H)
  let : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀:=whole H)⟩
  let : μ.IsAddLeftInvariant := by unfold μ; infer_instance
  have ht := translated H μ x hd
  by_contra hx
  let A := Set.range (fun a : H => x+a.val)
  have ha : IsClosed A :=
    (isCompact_range (continuous_const.add continuous_subtype_val)).isClosed
  have hh : IsClosed (H : Set (UnitAddTorus d)) := isCompact_iff_compactSpace.mpr
    (show CompactSpace H from inferInstance) |>.isClosed
  have hdis : Disjoint (H : Set (UnitAddTorus d)) A := by
    rw [Set.disjoint_left]
    rintro _ h ⟨a,rfl⟩
    exact hx (by simpa using H.sub_mem h a.property)
  obtain ⟨f,hf,hf',_⟩ := exists_continuous_zero_one_of_isClosed hh ha hdis
  let F : C(UnitAddTorus d,ℂ) := ⟨fun y => f y,Complex.continuous_ofReal.comp f.continuous⟩
  have he := congrArg (fun L : C(UnitAddTorus d,ℂ) →L[ℂ] ℂ => L F) ht
  change (∫ a : H, (f (x+a.val) : ℂ) ∂μ) = ∫ a : H, (f (0+a.val) : ℂ) ∂μ at he
  have h₁ (a : H) : f (x+a.val) = 1 := hf' (Set.mem_range_self a)
  have h₀ (a : H) : f a.val = 0 := hf a.property
  simp [h₁,h₀] at he

theorem target {V : Times} (h : Windows V) (x : UnitAddTorus d) :
    -x ∈ pool V x := by
  have : CompactSpace (poolGroup h x) := isCompact_iff_compactSpace.mp (pool_closed x).isCompact
  exact (poolGroup h x).neg_mem (contained _ x (detects h x))

end Katznelson.Lifting.Averaging
end
