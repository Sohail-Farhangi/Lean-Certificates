module
public import Revision.UHit

/-! A countable family interpolating between any compact set and an open neighborhood. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Sections
open TopologicalSpace
open scoped ENNReal

variable {K : Type} [MetricSpace K] [CompactSpace K]
abbrev Index (K : Type) [MetricSpace K] [CompactSpace K] :=
  Finset (↥(countableBasis K))

def grid (i : Index K) : Set K := ⋃ z ∈ i, z.val

theorem opened (i : Index K) : IsOpen (grid i) :=
  isOpen_biUnion fun z _ => (isBasis_countableBasis K).isOpen z.property

theorem cushion {C U : Set K} (hc : IsCompact C) (ho : IsOpen U) (h : C ⊆ U) :
    ∃ i : Index K, C ⊆ grid i ∧ grid i ⊆ U := by
  classical
  let I := {z : ↥(countableBasis K) // z.val ⊆ U}
  have hh : C ⊆ ⋃ z : I, z.val.val := by
    intro x hx
    obtain ⟨W,hw,hx',he⟩ := (isBasis_countableBasis K).exists_subset_of_mem_open (h hx) ho
    exact Set.mem_iUnion.mpr ⟨⟨⟨W,hw⟩,he⟩,hx'⟩
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover _ (fun z : I =>
    (isBasis_countableBasis K).isOpen z.val.property) hh

  refine ⟨F.image Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,hx'⟩ := Set.mem_iUnion₂.mp (hF hx)
    exact Set.mem_iUnion₂.mpr ⟨z.val,Finset.mem_image_of_mem _ hz,hx'⟩
  intro x hx
  obtain ⟨z,hz,hx'⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
  exact u.property hx'

variable [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsFiniteMeasure ν]

def error (ν : Measure K) (O : Set K) (n : ℕ) : ℝ≥0∞ := ν O / ((n:ℝ≥0∞) + 1)

theorem approx {A : Set K} (ha : MeasurableSet A) (hp : 0 < ν A) (n : ℕ) :
    ∃ i : Index K, ν (grid i \ A) < error ν (grid i) n := by
  obtain ⟨C,hc,hc',hh⟩ := ha.exists_lt_isCompact_of_ne_top (measure_ne_top ν _) hp
  have he : 0 < error ν C n := ENNReal.div_pos hh.ne' (by finiteness)
  obtain ⟨U,hu,ho,_,hb⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top ν _) he.ne'
  obtain ⟨i,hi,hj⟩ := cushion hc' ho (hc.trans hu)
  exact ⟨i,lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff_left hj))
    (lt_of_lt_of_le hb (ENNReal.div_le_div_right (measure_mono hi) _))⟩

end Sections

end Katznelson.Lifting
end
