module
public import Revision.UBaseTime

/-! Point extensions are rotations. Base placement gives all required returns for their measurable factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



open Sections RegisterAction
variable {G : Type} [Group G] [TopologicalSpace G] {T J : G}
    {Z Y : Process}
    {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure]

namespace GroupCover
variable (p : GroupCover Z Y K ν)

omit [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K] [BorelSpace K] [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsOpenPosMeasure] in
theorem rotation (hz : Subsingleton Z.Y) (z : Z.Y) (m : ℤ) :
    p.c m z = (p.c 1 z)^m := by
  have he (a b : ℤ) : p.c (a+b) z = p.c a z * p.c b z :=
    (p.add a b z).trans (by rw [hz.elim (Z.R b z) z])
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    have hh := he 0 0
    rw [zero_add] at hh
    exact (mul_left_cancel (show p.c 0 z * 1 = p.c 0 z * p.c 0 z by rw [mul_one]; exact hh)).symm
  | succ n ih => rw [he,ih,zpow_add,zpow_one]
  | pred n ih =>
    suffices p.c (-(n:ℤ)-1) z * p.c 1 z = (p.c 1 z)^(-(n:ℤ)-1) * p.c 1 z from mul_right_cancel this
    rw [← he,sub_add_cancel,ih,← zpow_add_one,sub_add_cancel]

include p in
theorem first (hz : Subsingleton Z.Y) (h : Place T J) : Good T Y J := by
  intro U hu W hw l A ha F hf hs
  have hh : 0 < (Z.μ.prod ν) (p.π ⁻¹' A) := by
    rw [p.mp.measure_preimage ha.1.nullMeasurableSet]; exact ha.2
  obtain ⟨B,hb,V,hv,he⟩ := positive_core p.multiplier (ha.1.preimage p.mp.measurable) hh hf
  obtain ⟨z,hz'⟩ := nonempty_of_measure_ne_zero hb.2.ne'
  have hm := (eventually_all_finite hf).mpr fun f h' => nearly (p.c 1 z) hv (hs f h')
  obtain ⟨t,ht,⟨hw',hn⟩,hu'⟩ := PlaceTime h hu (inter_mem hw hm) l
  refine ⟨t,ht,hw',hu',p.cover.transfer ha hf hb ?_⟩
  intro y hy
  apply he t y hy
  intro f h'
  refine ⟨(hz.elim z (Z.R (f t) y)) ▸ hz',?_⟩
  change p.c _ _ ∈ V
  rw [hz.elim y z,p.rotation hz]; exact hn f h'
end GroupCover

end Katznelson.Lifting
end
