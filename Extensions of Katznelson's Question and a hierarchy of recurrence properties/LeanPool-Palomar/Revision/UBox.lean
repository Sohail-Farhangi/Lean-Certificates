module
public import Revision.UCocycle

/-! Finite cylinders and common control of all the coordinates in a cylinder. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
variable {K I : Type} [TopologicalSpace K]

theorem box {x : I → K} {U : Set (I → K)} (hu : U ∈ 𝓝 x) :
    ∃ (F : Set I) (V : I → Set K), F.Finite ∧ (∀ i, V i ∈ 𝓝 (x i)) ∧
      ∀ y, (∀ i ∈ F, y i ∈ V i) → y ∈ U := by
  rw [nhds_pi] at hu
  obtain ⟨F,hF,V,hV,hs⟩ := Filter.mem_pi.mp hu
  exact ⟨F,V,hF,hV,fun _ h => hs h⟩

theorem uniform_box {k : K} {U : Set (I → K)} (hu : U ∈ 𝓝 (fun _ => k)) :
    ∃ (F : Set I) (V : Set K), F.Finite ∧ IsOpen V ∧ k ∈ V ∧
      ∀ y : I → K, (∀ i ∈ F, y i ∈ V) → y ∈ U := by
  obtain ⟨F,W,hF,hW,hs⟩ := box hu
  have hh : ∀ᶠ z in 𝓝 k, ∀ i ∈ F, z ∈ W i :=
    (eventually_all_finite hF).mpr fun i _ => hW i
  obtain ⟨V,h,ho,hk⟩ := mem_nhds_iff.mp hh
  exact ⟨F,V,hF,ho,hk,fun y hy => hs _ (fun i hi => h (hy i hi) i hi)⟩

theorem same_box {x : I → K} {U : Set (I → K)} (hu : U ∈ 𝓝 x) :
    ∃ (F : Set I) (V : Set (I → K)), F.Finite ∧ V ∈ 𝓝 x ∧
      ∀ y ∈ V, ∀ z, (∀ i ∈ F, z i = y i) → z ∈ U := by
  obtain ⟨F,W,hF,hW,hs⟩ := box hu
  refine ⟨F,F.pi W,hF,?_,fun y hy z h => hs z (fun i hi => (h i hi).symm ▸ hy i hi)⟩
  rw [nhds_pi]
  exact Filter.mem_pi.mpr ⟨F,hF,W,hW,Set.Subset.rfl⟩

theorem piece {Z : Process} [CompactSpace K] {S : Set Z.Y} (hs : Z.Pos S)
    (f : Z.Y → K) (hf : ∀ V, IsOpen V → MeasurableSet (f ⁻¹' V)) :
    ∃ x, ∀ U ∈ 𝓝 x, ∃ D, Z.Pos D ∧ D ⊆ S ∩ f ⁻¹' U := by
  classical
  by_contra! h
  choose U hu h using h
  obtain ⟨M,hm⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr
      ⟨x,mem_interior_iff_mem_nhds.mpr (hu x)⟩)
  have hz (i : K) : Z.μ (S ∩ f ⁻¹' interior (U i)) = 0 := by
    by_contra hh
    exact h i _ ⟨hs.1.inter (hf _ isOpen_interior),pos_iff_ne_zero.mpr hh⟩
      (Set.inter_subset_inter_right _ (Set.preimage_mono interior_subset))
  refine hs.2.ne' (measure_mono_null ?_
    ((measure_biUnion_null_iff M.countable_toSet).mpr fun i _ => hz i))
  intro y hy
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hm (Set.mem_univ (f y)))
  exact Set.mem_iUnion₂.mpr ⟨i,hi,hy,he⟩

end RegisterAction

end Katznelson.Lifting
end
