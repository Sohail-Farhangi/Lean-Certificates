module

public import PCoeff.Tape

/-! # Reading a label from a countable collection of disjoint measurable cells -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Tape
open Pressure
variable {ι : Type} {j n m : ℕ} {l i : ℤ}

open scoped Classical
variable {Z : Type} [MeasurableSpace Z] {F : ι → Set Z} {i₀ : ι} {x : Z}


def select (F : ι → Set Z) (i₀ : ι) (x : Z) :=
  if h : ∃ i, x ∈ F i then h.choose else i₀

omit [MeasurableSpace Z] in
theorem select_eq (hd : Pairwise (Function.onFun Disjoint F)) {j : ι} (hx : x ∈ F j) :
    select F i₀ x = j := by
  have h : ∃ i, x ∈ F i := ⟨j,hx⟩
  rw [select,dite_eq_left h]
  by_contra he
  exact Set.disjoint_left.mp (hd he) h.choose_spec hx

theorem select_meas [Countable ι] [MeasurableSpace ι]
    (hd : Pairwise (Function.onFun Disjoint F)) (hm : ∀ i, MeasurableSet (F i)) :
    Measurable (select F i₀) := by
  intro S hs
  have he : select F i₀ ⁻¹' S = (⋃ i ∈ S, F i) ∪
      ((⋃ i, F i)ᶜ ∩ (fun _ : Z ↦ i₀) ⁻¹' S) := by
    ext x
    by_cases hx : ∃ i, x ∈ F i
    · obtain ⟨j,hx⟩ := hx
      rw [Set.mem_preimage,select_eq hd hx]
      refine ⟨fun h ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨j,h,hx⟩),fun h ↦ ?_⟩
      rcases h with h|h
      · obtain ⟨i,hi,hh⟩ := Set.mem_iUnion₂.mp h
        have e : i = j := by
          by_contra he; exact Set.disjoint_left.mp (hd he) hh hx
        exact e ▸ hi
      exact False.elim (h.1 (Set.mem_iUnion.mpr ⟨j,hx⟩))
    rw [Set.mem_preimage,select,dite_eq_right hx]
    refine ⟨fun h ↦ Or.inr ⟨fun hv ↦ hx (Set.mem_iUnion.mp hv),h⟩,fun h ↦ ?_⟩
    rcases h with h|h
    · obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
      exact False.elim (hx ⟨i,hi⟩)
    exact h.2
  rw [he]
  exact (MeasurableSet.biUnion (Set.to_countable S) (fun i _ ↦ hm i)).union
    ((MeasurableSet.iUnion hm).compl.inter (measurable_const hs))

end Tape
end PMix.Fixed
