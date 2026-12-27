module
public import Revision.Prescribe
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! In a probability space a countable family of sets of fixed positive measure has a finite subfamily meeting every member. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function MeasureTheory
open TopologicalSpace

open scoped ENNReal symmDiff
open UniformSpace

theorem meets {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    (D : ℤ → Set Y) (hm : ∀ n, MeasurableSet (D n))
    {δ : ℝ≥0∞} (hδ : 0 < δ) (hd : ∀ n, ν (D n) = δ) :
    ∃ L : Finset ℤ, ∀ n, ∃ i ∈ L, ∃ y, y ∈ D n ∧ y ∈ D i := by
  let E (L : Finset ℤ) := ⋃ i ∈ L, D i
  have mono : Monotone E :=
    fun _ _ h _ hx => by
      obtain ⟨i,hi,he⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i,h hi,he⟩
  have hc : ν (⋃ L, E L) < ν (⋃ L, E L) + δ :=
    ENNReal.lt_add_right (measure_ne_top _ _) hδ.ne'
  have hs := (tendsto_measure_iUnion_atTop (μ:=ν) mono).add
    (tendsto_const_nhds (x:=δ))
  obtain ⟨L,hL⟩ := (hs.eventually (lt_mem_nhds hc)).exists
  refine ⟨L,fun n => ?_⟩
  by_contra! hn
  have he : Disjoint (E L) (D n) := by
    apply Set.disjoint_left.mpr
    intro y hy h
    obtain ⟨i,hi,h'⟩ := Set.mem_iUnion₂.mp hy
    exact hn i hi y h h'
  have sub : E L ∪ D n ⊆ ⋃ L, E L := Set.union_subset (Set.subset_iUnion E L)
    (fun _ h => Set.mem_iUnion.mpr ⟨{n},Set.mem_iUnion₂.mpr ⟨n,by simp,h⟩⟩)
  have e := measure_mono (μ:=ν) sub
  rw [measure_union he (hm n),hd n] at e
  exact (not_le.mpr hL) e


end Katznelson.ZeroCase.Sections
end
