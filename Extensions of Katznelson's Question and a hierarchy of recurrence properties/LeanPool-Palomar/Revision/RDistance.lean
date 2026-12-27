module
public import Revision.ROrbit

/-! A continuous profile recording the distance from accessible group elements to a target. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

def atTime (z : Z.Y) (x : K) (i : ℤ) : ℝ :=
  if Z.R i z ∈ D then dist (p.c i z*x) u else 1

def gap (z : Z.Y) (x : K) := ⨅ i, p.atTime D u z x i

omit [CompactSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem lower (z : Z.Y) (x : K) : BddBelow (Set.range (p.atTime D u z x)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  unfold atTime
  split
  · exact dist_nonneg
  · exact zero_le_one

omit [BorelSpace K] in
theorem regular (z : Z.Y) : Continuous (p.gap D u z) := by
  apply Metric.continuous_iff.mpr
  intro y ε he
  have hc : UniformContinuous (fun q : K × K => q.1 * q.2) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_fst.mul continuous_snd)
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp hc _ (half_pos he)
  have hs (a b : K) (ha : dist a b < δ) : p.gap D u z a - p.gap D u z b ≤ ε/2 := by
    rw [sub_le_iff_le_add',gap,gap]
    apply le_ciInf_add
    intro i
    apply ciInf_le_of_le (p.lower D u z a) i
    unfold atTime
    split
    · have ht : dist (p.c i z*a) (p.c i z*b) < ε/2 :=
        hh (a:=(p.c i z,a)) (b:=(p.c i z,b)) (by simp [Prod.dist_eq,ha])
      exact sub_le_iff_le_add'.mp ((le_abs_self _).trans
        ((abs_dist_sub_le _ _ u).trans ht.le))
    · exact le_add_of_nonneg_right (half_pos he).le
  refine ⟨δ,hd,fun x hx => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨hs _ _ hx,hs _ _ (by rwa [dist_comm])⟩)
    (half_lt_self he)

end Raw
end Reduction

end Katznelson.Lifting
end
