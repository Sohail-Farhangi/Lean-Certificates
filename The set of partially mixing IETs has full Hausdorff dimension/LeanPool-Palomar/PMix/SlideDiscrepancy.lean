module

public import PMix.SlideFraction
public import PMix.SlideGap

/-! # Comparing two laws on a common layer -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν σ : Measure C.Points} [IsProbabilityMeasure ν] [IsProbabilityMeasure σ]
    {ε b : ℝ}

open PMix.Slicing

theorem weight_gap_one : Gap (C.weights ν) (C.weights σ) 1 := by
  intro S
  rw [C.weight_sum,C.weight_sum]
  exact (sub_le_self _ measureReal_nonneg).trans
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)

theorem layer_gap (hv : C.Invariant ν) (hs : C.Invariant σ)
    (hg : Gap (C.weights ν) (C.weights σ) b)
    {E : Set C.Points} (hm : MeasurableSet E) (he : C.Layer E)
    (hε : ε ≤ 1) (hp : ∀ i, ε ≤ C.fraction E i) :
    ν.real E - σ.real E ≤ (1-ε)*b := by
  rw [C.layer_mass hv hm he,C.layer_mass hs hm he]
  exact hg.contract C.total_weight C.total_weight hε hp (C.fraction_le E)

end PMix.Sectors.Board.Rows
