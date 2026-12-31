module

public import PCoeff.LarchUpper
public import PCoeff.CircuitMass

/-! # Disjoint ribbon and overlap at separate cuts -/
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

theorem ring (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hl : Walk q J r) (hY : Widths J y Y)
    (hi : n < (itinerary l i).length) (hj : m < (itinerary (l++J) j).length)
    (hn : N ≤ (itinerary l i).length) (hN : N ≤ (itinerary (l++J) j).length)
    (hij : i ∉ itinerary J j)
    (ha : r.jump Y j ≤ 0) (hb : d-r.jump Y j ≤ Y j) :
    Disjoint (ribbon p r (l++J) x Y j d m N) (ringSet p q l x y i d n N) := by
  apply Set.disjoint_left.mpr
  intro b hu hv
  obtain ⟨o,ho,ht⟩ := mem_iUnion₂.mp hu
  obtain ⟨w,hh,hs⟩ := mem_iUnion₂.mp hv
  have hd' := Ivy.separate h hp hw hl hY (back_lt hi ((Finset.mem_range.mp hh).trans_le hn))
    (back_lt hj ((Finset.mem_range.mp ho).trans_le hN)) hij
  have he : lane r Y j d m o ⊆ piece r.top Y j := fun _ ha' ↦ (lane_in ha' ha hb).1
  have he' : overlap q y i d ⊆ piece q.top y i := fun _ ha' ↦ (Circuit.both ha').1.1
  exact Set.disjoint_left.mp hd' (Set.image_mono he' hs) (Set.image_mono he ht)

end Larch
end RankBand
end PMix.Fixed
