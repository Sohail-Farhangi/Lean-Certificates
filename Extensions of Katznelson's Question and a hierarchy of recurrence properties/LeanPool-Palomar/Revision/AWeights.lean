module
public import Revision.AMin

/-! Weights are finite probability lists, repetitions of a support point permitted. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

structure Weight where
  I : Type
  finite : Fintype I
  w : I → ℝ
  t : I → ℤ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

attribute [instance] Weight.finite

namespace Weight
variable (α : Weight)
def On (V : Set ℤ) := ∀ i, α.t i ∈ V
def avg {E : Type} [AddCommGroup E] [Module ℝ E] (f : ℤ → E) :=
  ∑ i, α.w i • f (α.t i)

theorem mem {E : Type} [AddCommGroup E] [Module ℝ E] {S : Set ℤ} {f : ℤ → E}
    {x : E} (hx : x ∈ convexHull ℝ (f '' S)) :
    ∃ α : Weight, α.On S ∧ α.avg f = x := by
  obtain ⟨ι,hι,w,y,hw,hm,hy,he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose t ht ht' using hy
  refine ⟨⟨ι,hι,w,t,hw,hm⟩,ht,?_⟩
  change ∑ i, w i • f (t i) = _
  simp_rw [ht']
  exact he

theorem near {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℤ}
    {f : ℤ → E} {x : E} (hx : x ∈ closure (convexHull ℝ (f '' S))) {ε : ℝ} (he : 0 < ε) :
    ∃ α : Weight, α.On S ∧ dist (α.avg f) x < ε := by
  obtain ⟨y,hy,h⟩ := Metric.mem_closure_iff.mp hx ε he
  obtain ⟨a,ha,rfl⟩ := mem hy
  exact ⟨a,ha,(dist_comm _ _).trans_lt h⟩

end Weight

end Katznelson.Lifting.Averaging
end
