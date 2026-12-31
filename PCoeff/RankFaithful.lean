module

public import PCoeff.RankUpper
public import PCoeff.InkCount
public import PCoeff.PrismRank

/-! # Injective absolute coordinates give a single count class -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}


theorem faithful_run (hf : Prism.Faithful p) (hd : 0 < d) (ha : a ∈ good p x f (-d)) :
    Run p x f ⌊∑ i, f i⌋₊ d a := by
  obtain ⟨U,_,h,hv⟩ := ha.2.2
  simp only [first,last,max_eq_right (neg_nonpos.mpr hd.le),neg_neg,max_eq_left hd.le,sub_zero] at h
  have he := sub_eq_zero.mp (hf _ hv)
  refine ⟨U,h,?_,he⟩
  rw [← he,Ink.total,Nat.floor_natCast]

theorem faithful_bound (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : PMix.Window.Independent x)
    (hz : ∀ i, 0 < height p z i) (hf : Prism.Faithful p) (hd : 0 < d)
    (f : Fin k → ℝ) : heads (good p x f (-d)) p.top x d ≤ d :=
  single_count hp hx hi hz hd (meas_good ..) (fun _ ha ↦ faithful_run hf hd ha)

end RankBand

end PMix.Fixed
