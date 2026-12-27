module
public import Revision.YDDiff

/-! A finite palette on a compact group detecting small right differences. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
theorem palette {K : Type} [TopologicalSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    {V : Set K} (hv : V ∈ 𝓝 (1:K)) :
    ∃ (ι : Type) (_ : Fintype ι) (c : K → ι), ∀ x y, c x = c y → x * y⁻¹ ∈ V := by
  classical
  have ht (k : K) : ∃ U : Set K, IsOpen U ∧ k ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, x * y⁻¹ ∈ V := by
    have h : {p : K × K | p.1 * p.2⁻¹ ∈ V} ∈ 𝓝 (k,k) :=
      (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds (by simpa)
    rw [nhds_prod_eq] at h
    obtain ⟨A,hA,B,hB,hab⟩ := Filter.mem_prod_iff.mp h
    exact ⟨interior (A ∩ B),isOpen_interior,mem_interior_iff_mem_nhds.mpr (inter_mem hA hB),
      fun x hx y hy => hab (show (x,y) ∈ A ×ˢ B from
        ⟨(interior_subset hx).1,(interior_subset hy).2⟩)⟩
  choose U ho hu hs using ht
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun k _ => Set.mem_iUnion.mpr ⟨k,hu k⟩)
  have hm (k : K) : ∃ i : ↥s, k ∈ U i := by
    obtain ⟨i,hi,hk⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ k))
    exact ⟨⟨i,hi⟩,hk⟩
  choose c hc using hm
  exact ⟨↥s,inferInstance,c,fun x y he => hs _ x (hc x) y (by rw [he]; exact hc y)⟩

end Katznelson.Lifting.Averaging.FinitePattern
end
