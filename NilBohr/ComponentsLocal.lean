module

public import NilBohr.ComponentsChart
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Local properties of the path cover

The endpoint map on the path cover is open and locally injective. The
resulting local charts show that the cover is Hausdorff, locally compact
and locally path connected. Its kernel is central by connectedness when
the cover is connected.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components.PathCover

open Set Function Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem π_local (h : SmallPaths G) : IsLocalHomeomorph (π G) := by
  obtain ⟨W,hw,h1,hi⟩ := small_injective h
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let U := (fun y => x⁻¹ * y) ⁻¹' W
  have ho : IsOpen U := hw.preimage (continuous_const.mul continuous_id)
  refine ⟨U, ho.mem_nhds (show x ∈ U by simpa [U]),?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((π_cont G).comp continuous_subtype_val) ?_
      ((π_open h).comp ho.isOpenEmbedding_subtypeVal.isOpenMap)
  intro a b he
  change π G a.val = π G b.val at he
  exact Subtype.ext (mul_left_cancel (hi a.property b.property
    (show π G (x⁻¹ * a.val) = π G (x⁻¹ * b.val) by rw [map_mul,map_mul,he])))

theorem hausdorff [T2Space G] (h : SmallPaths G) : T2Space (Cover G) := by
  obtain ⟨W,hw,h1,hi⟩ := small_injective h
  apply IsTopologicalGroup.t2Space_of_one_sep
  intro x hx
  by_cases he : π G x = π G 1
  · exact ⟨W,hw.mem_nhds h1,fun h' => hx (hi h' h1 he)⟩
  · exact ⟨π G ⁻¹' ({π G x}ᶜ), ((isClosed_singleton.isOpen_compl).preimage
      (π_cont G)).mem_nhds (fun e => he (Eq.symm e)),fun hn => hn rfl⟩

/-- Local charts with model G. -/
@[instance_reducible]
def charts (h : SmallPaths G) : ChartedSpace G (Cover G) where
  atlas := univ
  chartAt x := ((π_local h).localInverseAt x).symm
  mem_chart_source _ := (π_local h).self_mem_localInverseAt_target
  chart_mem_atlas _ := mem_univ _

theorem locally_compact [LocallyCompactSpace G] (h : SmallPaths G) :
    LocallyCompactSpace (Cover G) := by
  let : ChartedSpace G (Cover G) := charts h
  exact ChartedSpace.locallyCompactSpace G _

theorem locally_path_connected [LocallyPathConnectedSpace G] (h : SmallPaths G) :
    LocallyPathConnectedSpace (Cover G) := by
  let : ChartedSpace G (Cover G) := charts h
  exact ChartedSpace.locallyPathConnectedSpace G _

theorem ker_central [T2Space G] [ConnectedSpace (Cover G)] (h : SmallPaths G) :
    (π G).ker ≤ Subgroup.center (Cover G) := by
  let : T2Space (Cover G) := hausdorff h
  intro x hx
  change π G x = 1 at hx
  apply Subgroup.mem_center_iff.mpr
  have he : (π G) ∘ (fun z => z * x) = (π G) ∘ (fun z => x * z) := by
    funext z
    simp only [comp_apply,map_mul,hx,mul_one,one_mul]
  have hs := (T2Space.isSeparatedMap (π G)).eq_of_comp_eq (π_local h).isLocallyInjective
    (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    he 1 (by simp)
  exact fun z => congrFun hs z

theorem nilpotent [T2Space G] [ConnectedSpace (Cover G)]
    [Group.IsNilpotent G] (h : SmallPaths G) : Group.IsNilpotent (Cover G) :=
  Subgroup.isNilpotent_of_ker_le_center (π G) (ker_central h)

end NilBohr.NilSystems.Components.PathCover
