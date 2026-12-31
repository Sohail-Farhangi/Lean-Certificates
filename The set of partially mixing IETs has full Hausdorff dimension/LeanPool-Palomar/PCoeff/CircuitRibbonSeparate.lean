module

public import PCoeff.CircuitRibbonMass

/-! # Disjointness of the shifted strip from every other tower -/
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


namespace Circuit
open Prism Tide Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

theorem ribbon_separate (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : m < (itinerary l i).length) (hn : N ≤ (itinerary l i).length)
    (hj : n ≤ (itinerary l j).length) (hij : i ≠ j) (hg : q.jump y i ≤ 0) (hw' : d-q.jump y i ≤ y i) (M : ℕ) :
    Disjoint (ribbon p q l x y i d m N) (shelf p q x y j d M n) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  obtain ⟨o,ho,ht⟩ := mem_iUnion₂.mp ha
  obtain ⟨b,hb,hu⟩ := mem_iUnion₂.mp hb
  have hd := h.level_disjoint hp hw (i:=i) (j:=j)
    (back_lt hi ((Finset.mem_range.mp ho).trans_le hn))
    ((Finset.mem_Ico.mp hb).2.trans_le hj) (fun h ↦ hij (congrArg Prod.fst h))
  have hs : lane q y i d m o ⊆ piece q.top y i := fun _ ha ↦ (lane_in ha hg hw').1
  exact Set.disjoint_left.mp hd (Set.image_mono hs ht) (Set.image_mono inter_subset_left hu)


end Circuit
end RankBand
end PMix.Fixed
