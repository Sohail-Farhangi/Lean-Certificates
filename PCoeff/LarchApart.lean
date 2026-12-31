module

public import PCoeff.IvyPair
public import PCoeff.CircuitTop

/-! # A surviving terminal strip against any omitted ancestor -/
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

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Larch
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}


open Shape

open Circuit

theorem apart (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y)
    (hn : n ≤ (itinerary l i).length) (hj : m < (itinerary (l++J) j).length)
    (hN : N ≤ (itinerary (l++J) j).length) (hij : i ∉ itinerary J j)
    (ha : r.jump Y j ≤ 0) (hb : d-r.jump Y j ≤ Y j) :
    Disjoint (ribbon p r (l++J) x Y j d m N) (shelf p q x y i d M n) := by
  apply Set.disjoint_left.mpr
  intro a hu hv
  obtain ⟨o,ho,ht⟩ := mem_iUnion₂.mp hu
  obtain ⟨b,hh,hs⟩ := mem_iUnion₂.mp hv
  have hd := Ivy.separate h hp hw hl hY ((Finset.mem_Ico.mp hh).2.trans_le hn)
    (back_lt hj ((Finset.mem_range.mp ho).trans_le hN)) hij
  have he : lane r Y j d m o ⊆ piece r.top Y j := fun _ ha' ↦ (lane_in ha' ha hb).1
  exact Set.disjoint_left.mp hd (Set.image_mono inter_subset_left hs) (Set.image_mono he ht)

end Larch
end RankBand
end PMix.Fixed
