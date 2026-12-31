module

public import PCoeff.RankPlace

/-! # Every visited point has rank inside its empirical piece -/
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


theorem rank_strict (hl : l < n) (hy : T^[l] a < t) :
    rank T n a (T^[l] a) < rank T n a t := by
  refine Finset.sum_lt_sum ?_ ⟨l,Finset.mem_range.mpr hl,?_⟩
  · intro j _
    unfold probe
    split_ifs <;> linarith
  simp [probe,hy]

theorem inside (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : follows p x U a b)
    (hl : l < U.length) (hy : (p.iet x)^[l] a ∈ piece p.top x i) :
    rank (p.iet x) U.length a ((p.iet x)^[l] a) ∈ piece p.top (vector U) i := by
  refine ⟨?_,?_⟩
  · rw [← (chart_left hp hx hf i).1]
    exact rank_mono _ _ _ hy.1
  rw [← (chart_right hp hx hf i).1]
  exact rank_strict hl hy.2

end RankBand

end PMix.Fixed
