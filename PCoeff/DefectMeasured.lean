module

public import PCoeff.DefectRecordExists
public import PCoeff.DefectZone

/-! # A cellwise upper bound by the two right-endpoint strips -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


variable {hm : Measurable (Function.uncurry P)} {w : List (Fin k)}

theorem measured (hs : |s| ≤ d) (ht : 0 < t) (hw : cost (height p z) w = t)
    (hp : Separated p (height p z)) (i : Fin k) :
    volume.real ((cell Z hm i).pull (seek W s t)) ≤
      L p z i * share (Edge.good p x (vector w) s) (piece p.top x i) +
      dn p z i * share (Edge.good p x (vector w) s) (piece p.bottom x i) := by
  let G := Edge.good p x (vector w) s
  let E := zone G (L p x i) (x i) 0 (L p z i)
  let F := zone G (R p x i) (x i) (L p z i) (roof p z i)
  have he : (cell Z hm i).pull (seek W s t) ⊆ E ∪ F := by
    rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,hq⟩
    change u ∈ Ico 0 (x i) at hu
    change y ∈ Ico 0 (height p z i) at hy
    rw [height_roof] at hy
    rcases lt_or_ge y (L p z i) with h'|h'
    · have hr : y ∈ Ico 0 (L p z i) := ⟨hy.1,h'⟩
      obtain ⟨v,hv⟩ := h.read_low Z hs ht hu hr hq
      exact Or.inl (zone_mem hu hr (hv.good hp hw))
    have hr : y ∈ Ico (L p z i) (roof p z i) := ⟨h',hy.2⟩
    obtain ⟨v,hv⟩ := h.read_high Z hs ht hu hr hq
    exact Or.inr (zone_mem hu hr (hv.good hp hw))
  have hn : volume (E ∪ F) ≠ ⊤ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(zone_finite _ _ _ _ _).lt_top,(zone_finite _ _ _ _ _).lt_top⟩) |>.ne
  refine ((measureReal_mono he hn).trans (measureReal_union_le _ _)).trans_eq ?_
  have h' : L p z i ≤ roof p z i := by rw [roof]; linarith only [Z.below i]
  unfold E F
  rw [zone_vol _ _ _ (Z.above i),zone_vol _ _ _ h',sub_zero,
    show roof p z i - L p z i = dn p z i by rw [roof,dn]; unfold R;ring]
  rfl

end Room

end Defect

end PMix.Fixed
