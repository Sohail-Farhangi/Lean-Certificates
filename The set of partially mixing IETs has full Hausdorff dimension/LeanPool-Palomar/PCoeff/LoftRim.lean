module

public import PCoeff.LoftMean
public import PCoeff.HarborRim

/-! # From two prefix classes and parity separation to the full top rim bound -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


open Harbor Prism.Hinge.Strand

theorem head_bound (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (hd : 0 < d) {w : Fin k} (ht : Two p w) (hG : Gap p x d w) (f : Fin k → ℝ) :
    rim p x f (-d) ≤ d := by
  rw [rim,abs_neg,abs_of_pos hd,← near_mass hp.1 hx (meas_good ..)]
  refine measure_bound hp hx hi hz hd ((meas_good ..).inter (near_meas ..))
    inter_subset_left ht hG ?_
  rintro a ⟨_,ha⟩
  obtain ⟨i,hm,he⟩ := mem_iUnion.mp ha
  exact ⟨i,sub_lt_iff_lt_add.mpr he,hm.1⟩

end Loft
end Relay
end RankBand
end PMix.Fixed
