module
public import Revision.JChain

/-! A countable family from a chain separates all disjoint compact sets in the meet. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
namespace Kin

theorem mesh {c : Set (Kin T)} (hc : IsChain (· ≥ ·) c) (b : c) (d : X × X → ℝ)
    (hd : Continuous d) (hz : ∀ x y, (meet c).r x y → d (x,y) = 0)
    {ε : ℝ} (he : 0 < ε) : ∃ a : c, ∀ x y, a.val.r x y → d (x,y) < ε := by
  let U := fun i : c => {z : X × X | i.val.r z.1 z.2}ᶜ
  have ho (i : c) : IsOpen (U i) := i.val.closed.isOpen_compl
  obtain ⟨s,hs⟩ := (isClosed_le continuous_const hd).isCompact.elim_finite_subcover U ho
    (show {z | ε ≤ d z} ⊆ ⋃ i, U i from by
      rintro ⟨x,y⟩ hxy
      by_contra hn
      have h : (meet c).r x y := by
        intro B hB
        by_contra hh
        exact hn (Set.mem_iUnion.mpr ⟨⟨B,hB⟩,hh⟩)
      exact he.not_ge ((show ε ≤ d (x,y) from hxy).trans_eq (hz x y h)))
  obtain ⟨a,ha⟩ := beneath hc b s
  refine ⟨a,fun x y hxy => lt_of_not_ge fun hh => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs (show (x,y) ∈ {z | ε ≤ d z} from hh))
  obtain ⟨hj,hj'⟩ := Set.mem_iUnion.mp hj
  exact hj' (ha j hj x y hxy)

end Kin

end Katznelson.Hull
end
