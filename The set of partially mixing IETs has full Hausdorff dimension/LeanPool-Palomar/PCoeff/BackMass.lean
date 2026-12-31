module

public import PCoeff.BackLength

/-! # Floor bands over right edges -/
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


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back

def shelf (p q : Rows (Fin k)) (x y : Fin k → ℝ) (i : Fin k) (d : ℝ) (m n : ℕ) :=
  ⋃ j ∈ Finset.Ico m n, (p.iet x)^[j] '' strip q.top y i d

theorem shelf_base (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (i : Fin k)
    (d : ℝ) (m n : ℕ) : shelf p q x y i d m n ⊆ base x :=
  iUnion₂_subset (fun j _ ↦ (Set.image_mono inter_subset_left).trans (h.level_base hp hw i j))

theorem shelf_mass (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hn : n ≤ (itinerary l i).length) (hd : 0 ≤ d) (m : ℕ) :
    MeasurableSet (shelf p q x y i d m n) ∧
      volume.real (shelf p q x y i d m n) = ((n-m:ℕ):ℝ) * min (y i) d := by
  have ht (j) (hj : j ∈ Finset.Ico m n) := (Finset.mem_Ico.mp hj).2.trans_le hn
  have hf (j) (hj : j ∈ Finset.Ico m n) :=
    raw_portion (S:=strip q.top y i d) h hp hw (ht j hj) inter_subset_left (strip_meas _ _ i d)
  refine ⟨(Finset.Ico m n).measurableSet_biUnion fun j hj ↦ (hf j hj).1,?_⟩
  rw [shelf,measureReal_biUnion_finset _ (fun j hj ↦ (hf j hj).1)
    (fun j _ ↦ measure_ne_top_of_subset ((Set.image_mono inter_subset_left).trans
      (h.level_base hp hw i j)) (finite_base x))]
  · rw [Finset.sum_congr rfl (fun j hj ↦ (hf j hj).2),Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,
      strip_volume ((h.width_iff.mp hw).1 _).le hd]
  intro a ha b hb hab
  exact (h.level_disjoint hp hw (i:=i) (j:=i) (ht a ha) (ht b hb)
    (by simpa using hab)).mono (Set.image_mono inter_subset_left) (Set.image_mono inter_subset_left)


end Back

end Tide
end RankBand
end PMix.Fixed
