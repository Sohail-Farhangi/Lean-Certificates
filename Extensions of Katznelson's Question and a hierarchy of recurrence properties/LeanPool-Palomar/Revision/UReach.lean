module
public import Revision.UPlus

/-! Ultrafilter limits of compact sets, expressed by their neighborhood tests rather than a hyperspace metric. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Ultra} {A B : ℤ → Set X}

def reach (p : Ultra) (A : ℤ → Set X) :=
  {x | ∀ U ∈ 𝓝 x, ∀ᶠ t in baseF p, ∃ y ∈ A t, y ∈ U}

theorem reach_closed (p : Ultra) (A : ℤ → Set X) : IsClosed (reach p A) := by
  apply isClosed_of_closure_subset
  intro x h U hU
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp h _ (eventually_eventually_nhds.mpr hU)
  exact hy' U hy

theorem reach_mono (h : ∀ᶠ t in baseF p, A t ⊆ B t) : reach p A ⊆ reach p B := by
  intro x hx U hU
  filter_upwards [hx U hU,h] with t ⟨y,hy,hz⟩ he
  exact ⟨y,he hy,hz⟩

theorem tight {C : Set X} (hc : IsCompact C) (h : ∀ x ∈ C, x ∉ reach p A) :
    ∀ᶠ t in baseF p, ∀ x ∈ C, x ∉ A t := by
  classical
  have hh (x : C) : ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ᶠ t in baseF p, ∀ y ∈ U, y ∉ A t := by
    have hh := h _ x.property
    unfold reach at hh
    simp only [Set.mem_ofPred_eq] at hh
    push Not at hh
    obtain ⟨U,hU,h'⟩ := hh
    refine ⟨interior U,isOpen_interior,mem_interior_iff_mem_nhds.mpr hU,?_⟩
    apply h'.mono
    exact fun _ he y hy ha => he y ha (interior_subset hy)
  choose U ho hx hu using hh
  obtain ⟨K,hK⟩ := hc.elim_finite_subcover U ho
    (fun x hx' => Set.mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  filter_upwards [eventually_all_finset K |>.mpr (fun i _ => hu i)] with t ht x hx'
  obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp (hK hx')
  exact ht i hi x he

theorem reach_nonempty [CompactSpace X] (h : ∀ᶠ t in baseF p, (A t).Nonempty) :
    (reach p A).Nonempty := by
  by_contra hh
  obtain ⟨t,ht,x,hx⟩ := ((tight isCompact_univ (fun x _ hx => hh ⟨x,hx⟩)).and h).exists
  exact ht x trivial hx

end Katznelson.Lifting
end
