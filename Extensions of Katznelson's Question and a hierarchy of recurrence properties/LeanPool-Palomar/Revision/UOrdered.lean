module
public import Revision.UReach

/-! Order of addition and the iterated limit of compact sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


variable {X : Type} [TopologicalSpace X] {p q : Ultra} {A B : ℤ → Set X}

theorem reach_congr (h : A =ᶠ[baseF p] B) : reach p A = reach p B :=
  Set.Subset.antisymm (reach_mono (h.mono fun _ hh => hh.le))
    (reach_mono (h.mono fun _ hh => hh.ge))

theorem reach_sum [CompactSpace X] [T2Space X] :
    reach (p+q) A = reach p (fun t => reach q (fun s => A (t+s))) := by
  ext x
  constructor
  · intro hx U hU
    obtain ⟨V,hv,hc,hs⟩ := exists_mem_nhds_isClosed_subset hU
    filter_upwards [(Ultrafilter.eventually_add _ _ _).mp (hx V hv)] with t ht
    by_contra hh
    have hd : ∀ y ∈ V, y ∉ reach q (fun s => A (t+s)) := fun y hy ha => hh ⟨y,ha,hs hy⟩
    obtain ⟨s,⟨y,ha,hb⟩,h⟩ := (ht.and (tight hc.isCompact hd)).exists
    exact h y hb ha
  intro hx U hU
  rw [Ultrafilter.eventually_add]
  filter_upwards [hx _ (eventually_eventually_nhds.mpr hU)] with t ⟨y,hy,hu⟩
  exact hy U hu

end Katznelson.Lifting
end
