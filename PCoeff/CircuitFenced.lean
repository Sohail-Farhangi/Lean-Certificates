module

public import PCoeff.CircuitGroup

/-! # Every further tall upper flag spends only the remaining error -/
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


theorem fenced (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ 1)
    (hg : rim p x f s ≤ |s|) (hij : i ≠ j) (hd : |s| ≤ y i)
    (I : Finset (Fin k)) (hi : i ∉ I) (hj : j ∉ I)
    (hv : ∀ m ∈ I, height q z i ≤ Suspend.up q z m)
    (hb : |q.jump y i| ≤ ∑ m ∈ I, min (y m) |s|) :
    min (height q z i) (Suspend.up q z j) * min (y j) |s| ≤ volumeLoss p x f s := by
  have hr := report h hp hw hz ht |s|
  unfold Report at hr
  choose g hm ha he using hr
  simp only [mul_one] at he
  let N := ⌈min (height q z i) (Suspend.up q z j)⌉₊
  have he' (m) (hm' : m ∈ insert j I) : N ≤ g m + 1 := by
    apply Nat.ceil_le.mpr
    push_cast
    rcases Finset.mem_insert.mp hm' with rfl|hm'
    · exact (min_le_right ..).trans (he _)
    exact (min_le_left ..).trans ((hv m hm').trans (he _))
  have hN : N ≤ (itinerary l i).length := by
    have hx := scale_height h hp ht i
    rw [mul_one] at hx
    exact Nat.ceil_le.mpr ((min_le_left ..).trans hx)
  have hh := group h hp hw g hm ha f (insert j I)
    (by simpa using And.intro hij hi) hN
  rw [Finset.sum_congr rfl (g:=fun m ↦ (N:ℝ)*min (y m) |s|)
    (fun m hm' ↦ by rw [min_eq_right (he' m hm')]),← Finset.mul_sum,Finset.sum_insert hj] at hh
  have hn := Nat.cast_nonneg (α:=ℝ) N
  have he₁ := volume_overlap q y i |s|
  rw [min_eq_right hd] at he₁
  refine (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (le_min ((h.width_iff.mp hw).1 j).le
    (abs_nonneg s))).trans ?_
  linarith only [hh,mul_le_mul_of_nonneg_left he₁ hn,
    mul_le_mul_of_nonneg_left hg hn,mul_le_mul_of_nonneg_left hb hn]

end Circuit
end RankBand
end PMix.Fixed
