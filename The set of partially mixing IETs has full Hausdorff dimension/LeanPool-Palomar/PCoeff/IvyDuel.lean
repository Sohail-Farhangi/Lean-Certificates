module

public import PCoeff.IvyBoth

/-! # Pairing upper flags on distinct cuts -/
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


namespace Ivy
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


open Tide
variable {J L : List (Arrow (Fin k))} {Y : Fin k → ℝ}

theorem duel (hr : Report p q l x y z K |s|) (h : Walk p l q)
    (hl : Walk q J r) (hY : Widths J y Y) (hw' : Widths (l++J) x Y)
    (hr' : Report p r (l++J) x Y v K |s|) (hv : v ∈ cone r)
    (hp : p.Valid) (hw : Widths l x y) (hz : z ∈ cone q) (hk : 0 ≤ K) (hg : rim p x f s ≤ |s|)
    (hij : i ∉ itinerary J j) :
    min (Suspend.up q z i) (Suspend.up r v j) *
      (min (y i) |s| + min (Y j) |s| - |s|) ≤ K * volumeLoss p x f s := by
  obtain ⟨m,hm,ha,ha'⟩ := hr i
  obtain ⟨n,hn,hb,hb'⟩ := hr' j
  let N := min (m+1) (n+1)
  have hh := both h hp hw hl hY hw' hm hn ha hb hij f N
  rw [min_eq_right (show N ≤ m+1 from min_le_left ..),
    min_eq_right (show N ≤ n+1 from min_le_right ..)] at hh
  have hn' : (N:ℝ) * (min (y i) |s| + min (Y j) |s| - |s|) ≤ volumeLoss p x f s := by
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) N)]
  have hm' : min (Suspend.up q z i) (Suspend.up r v j) ≤ K * N := by
    rw [show (N:ℝ) = min ((m:ℝ)+1) ((n:ℝ)+1) by simp [N,min_add_add_right],mul_comm, min_mul_of_nonneg _ _ hk]
    exact min_le_min ha' hb'
  rcases le_total 0 (min (y i) |s| + min (Y j) |s| - |s|) with he|he
  · refine (mul_le_mul_of_nonneg_right hm' he).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hn' hk
  exact (mul_nonpos_of_nonneg_of_nonpos (le_min (hz.1 i) (hv.1 j)) he).trans
    (mul_nonneg hk measureReal_nonneg)

end Ivy
end RankBand
end PMix.Fixed
