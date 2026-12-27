module
public import Revision.XUFinite

/-! A nonzero mass near a typical section gives finite nets for its whole orbit. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

variable {Y K : Type} [TopologicalSpace Y] [MeasurableSpace Y] [MetricSpace K]
    {S : System Y} {ν : ProbabilityMeasure Y}

theorem bounded {T : System K} (hi : ∀ n, Isometry (T n))
    (hs : S.InvariantLaw ν) (f : Y → K) (he : ∀ n y, f y = T n (f (S n y))) (y : Y)
    (hm : ∀ ε, MeasurableSet {z | dist (f z) (f y) < ε})
    (hp : ∀ ε > 0, 0 < (ν:Measure Y) {z | dist (f z) (f y) < ε}) :
    TotallyBounded (Set.range (fun n => T n (f y))) := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  let A := {z | dist (f z) (f y) < ε/2}
  let D (n : ℤ) := S n ⁻¹' A
  obtain ⟨L,hL⟩ := meets D (fun n => (hm _).preimage (hs n).measurable)
    (hp _ (half_pos hε)) (fun n => (hs n).measure_preimage (hm _).nullMeasurableSet)
  refine ⟨(fun n => T n (f y)) '' (L:Set ℤ),L.finite_toSet.image _,?_⟩
  rintro _ ⟨n,rfl⟩
  obtain ⟨i,hi',z,hn,hz⟩ := hL n
  have h (j : ℤ) (hj : z ∈ D j) : dist (T j (f y)) (f z) < ε/2 := by
    rw [he j z,(hi j).dist_eq,dist_comm]
    exact hj
  refine Set.mem_iUnion₂.mpr ⟨_,⟨i,hi',rfl⟩,Metric.mem_ball.mpr ?_⟩
  exact (dist_triangle_right _ _ (f z)).trans_lt (by linarith [h n hn,h i hz])

end Katznelson.ZeroCase.Sections
end
