module

public import NilBohr.ComponentsPaths
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Small paths and a local chart for the covering group

Use line segments in a chart about 1 to select small paths continuously.
Two paths with the same endpoint confined to the chart ball represent
the same point of the cover, by deforming both towards 1 in the chart.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.PathCover

open Set Function Topology
open scoped unitInterval

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous choice of small paths based at the identity. -/
def SmallPaths (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∃ (U : Set G) (h1 : 1 ∈ U) (r : U → paths G),
    IsOpen U ∧ Continuous r ∧ r ⟨1,h1⟩ = 1 ∧ ∀ x, endpoint G (r x) = x.val

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

include E in
theorem chart_paths [ChartedSpace E G] : SmallPaths G := by
  let e := chartAt E (1 : G)
  have h1 : (1 : G) ∈ e.source := mem_chart_source E _
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp e.open_target (e 1) (e.map_source h1)
  let U := e.source ∩ e ⁻¹' Metric.ball (e 1) ε
  have hu : IsOpen U := e.isOpen_inter_preimage Metric.isOpen_ball
  have hm : (1 : G) ∈ U := ⟨h1,Metric.mem_ball_self hε⟩
  let z : U × I → E := fun p =>
    (1 - (p.2 : ℝ)) • e 1 + (p.2 : ℝ) • e p.1.val
  have hc : Continuous (fun x : U => e x.val) :=
    e.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.1)
  have hz : Continuous z := by
    have ht : Continuous (fun p : U × I => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul (hc.comp continuous_fst))
  have hin (p : U × I) : z p ∈ e.target :=
    hball ((convex_ball _ _) (Metric.mem_ball_self hε) p.1.property.2
      (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel _ _))
  let F := fun p => e.symm (z p)
  have hf : Continuous F := e.symm.continuousOn.comp_continuous hz hin
  have h0 (x : U) : F (x,0) = 1 := by simpa [F,z] using e.left_inv h1
  have ht (x : U) : F (x,1) = x.val := by simpa [F,z] using e.left_inv x.property.1
  let r : U → paths G := fun x =>
    ⟨⟨fun t => F (x,t), hf.comp (continuous_const.prodMk continuous_id)⟩, h0 x⟩
  refine ⟨U,hm,r,hu,?_,?_,ht⟩
  · exact (ContinuousMap.continuous_of_continuous_uncurry (fun x => (r x).val) hf).subtype_mk _
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change e.symm ((1 - (t : ℝ)) • e 1 + (t : ℝ) • e 1) = 1
    rw [← add_smul,sub_add_cancel,one_smul,e.left_inv h1]

variable {E}

theorem endpoint_open (h : SmallPaths G) : IsOpenMap (endpoint G) := by
  obtain ⟨U,h1,r,ho,hc,hr,he⟩ := h
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro A hA
  change (endpoint G) ⁻¹' A ∈ 𝓝 (1 : paths G) at hA
  have ha := (hc.tendsto' _ _ hr) hA
  have hi := ho.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds ha
  refine Filter.mem_of_superset hi ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (he x) ▸ (show endpoint G (r x) ∈ A from hx)

theorem π_open (h : SmallPaths G) : IsOpenMap (π G) := by
  intro U hu
  have he : π G '' U = endpoint G '' ((QuotientGroup.mk : paths G → Cover G) ⁻¹' U) := by
    rw [show endpoint G = (π G) ∘ (QuotientGroup.mk : paths G → Cover G) from rfl,
      Set.image_comp,Set.image_preimage_eq _ QuotientGroup.mk_surjective]
  rw [he]
  exact endpoint_open h _ (hu.preimage QuotientGroup.continuous_mk)

/-- Projected small paths are completely determined by their endpoint. -/
theorem small_injective (h : SmallPaths G) :
    ∃ W : Set (Cover G), IsOpen W ∧ 1 ∈ W ∧ W.InjOn (π G) := by
  obtain ⟨U,h1,r,ho,hc,hr,he⟩ := h
  let D := {f : paths G | MapsTo f.val univ U}
  have hd : IsOpen D := (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ ho).preimage
    continuous_subtype_val
  let p : paths G → Cover G := QuotientGroup.mk
  refine ⟨p '' D,QuotientGroup.isOpenMap_coe _ hd,
    ⟨1,fun _ _ => h1,rfl⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ heq
  let F (a : paths G) (ha : a ∈ D) (t : I) : U := ⟨a.val t,ha (mem_univ t)⟩
  let B (a : paths G) (ha : a ∈ D) : C(I × I,G) :=
    ⟨fun z => (r (F a ha z.2)).val (unitInterval.symm z.1), by
      have hh : Continuous (F a ha) := a.val.continuous.subtype_mk _
      exact continuous_eval.comp
        ((continuous_subtype_val.comp (hc.comp (hh.comp continuous_snd))).prodMk
          (unitInterval.continuous_symm.comp continuous_fst))⟩
  have b0 (a : paths G) (ha : a ∈ D) (t : I) : B a ha (0,t) = a.val t := by
    change (r (F a ha t)).val (unitInterval.symm 0) = _
    rw [unitInterval.symm_zero]
    exact he _
  have b1 (a : paths G) (ha : a ∈ D) (t : I) : B a ha (1,t) = 1 := by
    change (r (F a ha t)).val (unitInterval.symm 1) = _
    rw [unitInterval.symm_one]
    exact (r _).property
  have be (t : I) (hh : f.val t = g.val t) (s : I) : B f hf (s,t) = B g hg (s,t) := by
    have he' : F f hf t = F g hg t := Subtype.ext hh
    exact congrArg (fun u => (r u).val (unitInterval.symm s)) he'
  apply QuotientGroup.eq.mpr
  refine ⟨(B f hf)⁻¹ * B g hg,?_,?_,?_,?_⟩
  · intro t
    rw [ContinuousMap.mul_apply,ContinuousMap.inv_apply,b0,b0]
    rfl
  · intro t
    rw [ContinuousMap.mul_apply,ContinuousMap.inv_apply,b1,b1,inv_mul_cancel]
  · intro s
    rw [ContinuousMap.mul_apply,ContinuousMap.inv_apply,
      be 0 (Eq.trans (show f.val 0 = 1 from f.property) (show g.val 0 = 1 from g.property).symm),
      inv_mul_cancel]
  · intro s
    rw [ContinuousMap.mul_apply,ContinuousMap.inv_apply,be 1 heq,inv_mul_cancel]

end NilBohr.NilSystems.Components.PathCover
