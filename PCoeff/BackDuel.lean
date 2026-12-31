module

public import PCoeff.BackReport
public import PCoeff.BackTwo

/-! # Paired right corner constraint -/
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

theorem Report.duel (hr : Report p q l x y z K |s|) (h : Walk p l q)
    (hp : p.Valid) (hw : Widths l x y) (hi : inside q z i) (hj : inside q z j) (hk : 0 ≤ K) (hg : rim p x f s ≤ |s|)
    (hij : i ≠ j) :
    min (corner q z i) (corner q z j) *
      (min (y i) |s| + min (y j) |s| - |s|) ≤ K * (|s|+volumeLoss p x f s) := by
  obtain ⟨m,hm,ha,ha'⟩ := hr i hi.1 hi.2
  obtain ⟨n,hn,hb,hb'⟩ := hr j hj.1 hj.2
  let N := min (m+1) (n+1)
  have hh := two_strips h hp hw hm hn ha hb hij f N
  rw [min_eq_right (show N ≤ m+1 from min_le_left ..),
    min_eq_right (show N ≤ n+1 from min_le_right ..)] at hh
  have hn' : (N:ℝ) * (min (y i) |s| + min (y j) |s| - |s|) ≤ (|s|+volumeLoss p x f s) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)]
  have hm' : min (corner q z i) (corner q z j) ≤ K * N := by
    rw [show (N:ℝ) = min ((m:ℝ)+1) ((n:ℝ)+1) by simp [N,min_add_add_right],mul_comm, min_mul_of_nonneg _ _ hk]
    exact min_le_min ha' hb'
  rcases le_total 0 (min (y i) |s| + min (y j) |s| - |s|) with he|he
  · refine (mul_le_mul_of_nonneg_right hm' he).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn' hk
  exact (mul_nonpos_of_nonneg_of_nonpos (le_min hi.1.le hj.1.le) he).trans
    (mul_nonneg hk (add_nonneg (abs_nonneg _) measureReal_nonneg))


end Back

end Tide
end RankBand
end PMix.Fixed
