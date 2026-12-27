module
public import Revision.ZOSpan

/-! The first-coordinate projection of the graph is a linear isomorphism onto the span. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (v : Pair → E)
def left : Graph v →ₗ[ℝ] Field v where
  toFun x := ⟨x.val.1,(first v x.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def right : Graph v →ₗ[ℝ] Field v where
  toFun x := ⟨x.val.2,(first v x.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem onto : Surjective (left v) := by
  have hv : Field v ≤ LinearMap.range ((Field v).subtype.comp (left v)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨_,graph_entry v a⟩,rfl⟩
  intro x
  obtain ⟨y,hy⟩ := hv x.property
  exact ⟨y,Subtype.ext hy⟩

theorem bij (h : ∀ i j, ⟪v i,v j⟫ = ⟪v (i+b 1),v (j+b 1)⟫) :
    Bijective (left v) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,onto v⟩
  intro x hx
  have he : x.val.1 = 0 := congrArg Subtype.val hx
  have ht : x.val.2 = 0 := by
    have hb := balance v h x.property x.property
    rw [he,inner_zero_left] at hb
    exact inner_self_eq_zero.mp hb.symm
  exact Subtype.ext (Prod.ext he ht)
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
