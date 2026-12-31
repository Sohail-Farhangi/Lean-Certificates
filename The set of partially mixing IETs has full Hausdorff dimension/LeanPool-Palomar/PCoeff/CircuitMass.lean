module

public import PCoeff.CircuitInside

/-! # Exact mass of the cyclic family of floors -/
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


theorem mass (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hi : m < (itinerary l i).length) (hn : N ≤ (itinerary l i).length) (d : ℝ) :
    MeasurableSet (ringSet p q l x y i d m N) ∧
      volume.real (ringSet p q l x y i d m N) = N * volume.real (overlap q y i d) := by
  have ht (j) (hj : j ∈ Finset.range N) := (Finset.mem_range.mp hj).trans_le hn
  have hs : overlap q y i d ⊆ piece q.top y i := fun _ ha ↦ (both ha).1.1
  have hf (j) (hj : j ∈ Finset.range N) :=
    raw_portion h hp hw (back_lt hi (ht j hj)) hs measurableSet_Ico
  refine ⟨(Finset.range N).measurableSet_biUnion fun j hj ↦ (hf j hj).1,?_⟩
  rw [ringSet,measureReal_biUnion_finset _ (fun j hj ↦ (hf j hj).1)
    (fun j _ ↦ measure_ne_top_of_subset ((Set.image_mono hs).trans
      (h.level_base hp hw i _)) (finite_base x))]
  · rw [Finset.sum_congr rfl (fun j hj ↦ (hf j hj).2),Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  intro a ha b hb hab
  exact (h.level_disjoint hp hw (i:=i) (j:=i) (back_lt hi (ht a ha)) (back_lt hi (ht b hb))
    (fun he ↦ different hi (ht a ha) (ht b hb) hab (congrArg Prod.snd he))).mono
      (Set.image_mono hs) (Set.image_mono hs)

end Circuit
end RankBand
end PMix.Fixed
