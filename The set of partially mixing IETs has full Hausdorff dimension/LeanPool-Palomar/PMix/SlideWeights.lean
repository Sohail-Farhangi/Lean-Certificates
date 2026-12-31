module

public import PMix.SlideTile

/-! # Label probabilities and their weight_sum sums -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open Finset

def weights (ν : Measure C.Points) (i : Fin (n+1)) := ν.real (C.tile i)

theorem apart {i j : Fin (n+1)} (h : i ≠ j) : Disjoint (C.tile i) (C.tile j) := by
  exact Set.disjoint_left.mpr fun p hp hq ↦
    h ((show C.label p = i from hp).symm.trans hq)

theorem weight_sum [IsFiniteMeasure ν] (S : Finset (Fin (n+1))) :
    ∑ i ∈ S, C.weights ν i = ν.real (C.label ⁻¹' (S : Set (Fin (n+1)))) := by
  have he : C.label ⁻¹' (S : Set (Fin (n+1))) = ⋃ i ∈ S, C.tile i := by
    ext p
    simp [tile]
  rw [he,measureReal_biUnion_finset (fun _ _ _ _ h ↦ C.apart h) (fun i _ ↦ C.mtile i)]
  rfl

theorem total_weight [IsProbabilityMeasure ν] : ∑ i, C.weights ν i = 1 := by
  rw [C.weight_sum]
  simp

theorem split_real [IsFiniteMeasure ν] {E : Set C.Points} (he : MeasurableSet E) :
    ν.real E = ∑ i, ν.real (C.tile i ∩ E) := by
  have hh : E = ⋃ i ∈ Finset.univ, C.tile i ∩ E := by
    ext p
    simp [tile]
  conv_lhs => rw [hh]
  rw [measureReal_biUnion_finset (fun _ _ _ _ h ↦
    (C.apart h).mono inter_subset_left inter_subset_left)
    (fun i _ ↦ (C.mtile i).inter he)]

end PMix.Sectors.Board.Rows
