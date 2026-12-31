module

public import PCoeff.LoftSlope
public import PCoeff.LoftBalance

/-! # One-sided alternatives for the deleted-rank difference -/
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


theorem rightward (ha : T^[n] a = a-d) (hb : T^[m+1] a = b)
    (hj : m+1+l = n+(j+1))
    (hi : Function.Injective (fun i : ℕ ↦ T^[i] (T a)))
    (hc : ∀ i < m, 1 ≤ α + shade T n l a b d (T^[i+1] a))
    (ht : α + shade T n l a b d t < 0)
    (hs : s ≤ t) : α + shade T n l a b d s ≤ α + shade T n l a b d t := by
  have he (t) : α + shade T n l a b d t =
      α + rank T j (T (a-d)) t - rank T m (T a) t := by
    rw [shade,delta,delete ha hb hj,add_sub_assoc]
  rw [he] at ht
  rw [he,he]
  refine below hi ?_ ht hs
  intro i hu
  rw [← he,← Function.iterate_succ_apply]
  exact hc i hu

theorem leftward (ha : T^[n] a = a-d) (hb : T^[m+1] a = b)
    (hj : m+1+l = n+(j+1))
    (hc : ∀ i < j, 0 ≤ α + shade T n l a b d (T^[i+1] (a-d)))
    (ht : α + shade T n l a b d t < 0)
    (hs : t ≤ s) : α + shade T n l a b d s ≤ α + shade T n l a b d t := by
  have he (t) : α + shade T n l a b d t =
      α + rank T j (T (a-d)) t - rank T m (T a) t := by
    rw [shade,delta,delete ha hb hj,add_sub_assoc]
  rw [he] at ht
  rw [he,he]
  refine above ?_ ht hs
  intro i hu
  rw [← he,← Function.iterate_succ_apply]
  exact hc i hu

end Loft
end Relay
end RankBand
end PMix.Fixed
