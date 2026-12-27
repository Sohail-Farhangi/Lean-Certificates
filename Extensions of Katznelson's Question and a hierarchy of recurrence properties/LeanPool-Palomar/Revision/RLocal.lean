module
public import Revision.ROrbit

/-! Make the transfer map nearly constant on a positive part of an arbitrary base event. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


theorem local_cell (b : Z.Y → K) (hb : Measurable b)
    {B : Set Z.Y} (hp : Z.Pos B) {V : Set K} (hv : V ∈ 𝓝 1) :
    ∃ D : Set Z.Y, Z.Pos D ∧ D ⊆ B ∧ ∃ W ∈ 𝓝 (1:K),
      ∀ z ∈ D, ∀ y ∈ D, ∀ k ∈ W, b y * k * (b z)⁻¹ ∈ V := by
  have H (x : K) : ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∃ W ∈ 𝓝 (1:K),
      ∀ a ∈ U, ∀ d ∈ U, ∀ k ∈ W, d * k * a⁻¹ ∈ V := by
    have h : Continuous (fun p : K × K × K => p.1 * p.2.1 * p.2.2⁻¹) :=
      (continuous_fst.mul continuous_snd.fst).mul continuous_snd.snd.inv
    obtain ⟨D,hd,E,he,hh⟩ := mem_nhds_prod_iff.mp
      (h.continuousAt (x:=(x,1,x)) (by simpa using hv))
    obtain ⟨W,hw,A,ha,hs⟩ := mem_nhds_prod_iff.mp he
    refine ⟨interior (A ∩ D),isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem ha hd),
      W,hw,fun a hA d hD k hk => ?_⟩
    exact hh (a:=(d,k,a)) ⟨(interior_subset hD).2,hs ⟨hk,(interior_subset hA).1⟩⟩
  choose U ho hx hs using H
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have he : ∃ x, 0 < Z.μ (B ∩ b ⁻¹' U x) := by
    by_contra! hn
    apply hp.2.ne'
    apply measure_mono_null (t:=⋃ x ∈ F, B ∩ b ⁻¹' U x)
    · intro z hz
      obtain ⟨x,hx',hu⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (b z)))
      exact Set.mem_iUnion₂.mpr ⟨x,hx',hz,hu⟩
    · exact measure_biUnion_null_iff F.countable_toSet |>.mpr fun x _ => nonpos_iff_eq_zero.mp (hn x)
  obtain ⟨x,hp'⟩ := he
  obtain ⟨W,hw,ht⟩ := hs x
  exact ⟨_,⟨hp.1.inter (hb (ho x).measurableSet),hp'⟩,Set.inter_subset_left,W,hw,
    fun z hz y hy => ht _ hz.2 _ hy.2⟩

end Reduction

end Katznelson.Lifting
end
