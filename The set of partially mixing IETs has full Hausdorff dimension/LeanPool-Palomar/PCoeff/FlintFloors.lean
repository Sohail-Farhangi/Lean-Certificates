module

public import PCoeff.FlintInside
public import PCoeff.TilesMass

/-! # Each early floor of an unrepresented label is charged in full -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem floors (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hz : ∀ j, 0 < height p z j) (hc : ∀ j, height p z j ≤ 1)
    (hn : N ≤ (itinerary M i).length)
    (ht : ∀ n < N, (n:ℝ) + height p z ⬝ᵥ f < height q (undo M z) i)
    (hg : ¬ InTower p M f i) :
    N * y i ≤ missed p x f := by
  let F := fails p x f
  have he (n) (hn' : n < N) : piece q.top y i ⊆ Tiles.bad p q x y F i n := by
    intro a ha
    exact ⟨ha,h.level_base hp hw i n ⟨a,ha,rfl⟩,
      fun ht' ↦ hg (inside h hp hw hz hc ha (hn'.trans_le hn) (ht n hn') ht')⟩
  change _ ≤ volume.real F
  rw [Tiles.count h hp hw hx (G:=F) sdiff_subset (fails_meas hp hx.1 f)]
  refine le_trans ?_ (Finset.single_le_sum
    (fun j _ ↦ Finset.sum_nonneg (fun n _ ↦ measureReal_nonneg)) (Finset.mem_univ i))
  calc
    _ = ∑ _n ∈ Finset.range N, volume.real (piece q.top y i) := by
      simp [piece,Real.volume_real_Ico,max_eq_left ((h.width_iff.mp hw).1 i).le]
    _ ≤ ∑ n ∈ Finset.range N, volume.real (Tiles.bad p q x y F i n) := by
      exact Finset.sum_le_sum fun n hn' ↦ measureReal_mono (he n (Finset.mem_range.mp hn'))
        (measure_ne_top_of_subset inter_subset_left (by simp [piece]))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun _ _ _ ↦ measureReal_nonneg)

end Flint
end Harbor
end RankBand
end PMix.Fixed
