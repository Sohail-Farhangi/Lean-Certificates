module

public import PCoeff.CircuitRibbon

/-! # The ribbon fills the full displacement on each selected floor -/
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


theorem ribbon_mass (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : m < (itinerary l i).length) (hn : N ≤ (itinerary l i).length)
    (hd : 0 ≤ d) (hg : q.jump y i ≤ 0) (hw' : d-q.jump y i ≤ y i) :
    volume.real (ribbon p q l x y i d m N) = N*d := by
  have ht (j) (hj : j ∈ Finset.range N) := (Finset.mem_range.mp hj).trans_le hn
  have hs (j) : lane q y i d m j ⊆ piece q.top y i := fun _ ha ↦ (lane_in ha hg hw').1
  have hf (j) (hj : j ∈ Finset.range N) :=
    raw_portion h hp hw (back_lt hi (ht j hj)) (hs j) measurableSet_Ico
  rw [ribbon,measureReal_biUnion_finset _ (fun j hj ↦ (hf j hj).1)
    (fun j _ ↦ measure_ne_top_of_subset ((Set.image_mono (hs j)).trans
      (h.level_base hp hw i _)) (finite_base x))]
  · rw [Finset.sum_congr rfl (fun j hj ↦ (hf j hj).2.trans (lane_area hd ..)),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  intro a ha b hb hab
  exact (h.level_disjoint hp hw (i:=i) (j:=i) (back_lt hi (ht a ha)) (back_lt hi (ht b hb))
    (fun he ↦ different hi (ht a ha) (ht b hb) hab (congrArg Prod.snd he))).mono
      (Set.image_mono (hs a)) (Set.image_mono (hs b))

end Circuit
end RankBand
end PMix.Fixed
