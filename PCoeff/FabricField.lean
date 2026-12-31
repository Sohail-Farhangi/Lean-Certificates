module

public import PCoeff.FabricVertical
public import PCoeff.FabricGlue
public import Mathlib.SetTheory.Cardinal.Subfield

/-! # A countable field containing all the seam translations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)


def data : Set ℝ := range B.w ∪ range B.r ∪ range B.L ∪ range B.R ∪
  range B.high ∪ range B.low ∪ {B.d,B.g}

def field := Subfield.closure B.data

theorem countable : Countable B.field := by
  have hs : B.data.Countable :=
    ((((((countable_range _).union (countable_range _)).union (countable_range _)).union
      (countable_range _)).union (countable_range _)).union (countable_range _)).union
      (Set.toFinite _).countable
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl)

theorem kw (i) : B.w i ∈ B.field := by
  apply Subfield.subset_closure
  simp only [data,mem_union]
  have h : B.w i ∈ range B.w := mem_range_self i
  tauto

theorem kr (i) : B.r i ∈ B.field := by
  apply Subfield.subset_closure
  simp only [data,mem_union]
  have h : B.r i ∈ range B.r := mem_range_self i
  tauto

theorem kL (i) : B.L i ∈ B.field := by
  apply Subfield.subset_closure
  simp only [data,mem_union]
  have h : B.L i ∈ range B.L := mem_range_self i
  tauto

theorem kR (i) : B.R i ∈ B.field := by
  apply Subfield.subset_closure
  simp only [data,mem_union]
  have h : B.R i ∈ range B.R := mem_range_self i
  tauto

theorem khigh (i) : B.high i ∈ B.field := by
  apply Subfield.subset_closure
  simp only [data,mem_union]
  have h : B.high i ∈ range B.high := mem_range_self i
  tauto

theorem klow (i) : B.low i ∈ B.field := by
  apply Subfield.subset_closure
  simp only [data,mem_union]
  have h : B.low i ∈ range B.low := mem_range_self i
  tauto

end Sheet

end Fabric

end PMix.Fixed
