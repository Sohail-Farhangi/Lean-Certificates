module

public import PCoeff.TwinFloor
public import PCoeff.TwinMove
public import PCoeff.TraverseMass

/-! # Counting one strip for every level of every tower -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Twins
open PMix.Fixed.Order PMix.Fixed.Mosaic


theorem miss_bound (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x)
    (hy : Normalized y) (hf : SomeMatch r x f d) :
    missed p y (product ℝ l *ᵥ f) ≤ Speed.length l * d := by
  have hh := transport_jump h hp x f
  rw [← (h.width_iff.mp hw).2] at hh
  rw [missed_eq hp hy.1 hh.symm,share,Tiles.count h hp hw hy inter_subset_right
    ((meas_good ..).compl.inter measurableSet_Ico),Speed.length,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  change _ ≤ tick l i * d
  have hv : tick l i * d = ∑ _ ∈ Finset.range (itinerary l i).length, d := by simp [tick_eq]
  rw [hv]
  exact Finset.sum_le_sum fun n hn ↦ strip_bound h hp hw hy rfl hf (i:=i) (n:=n) (Finset.mem_range.mp hn)

theorem Pair.qualifies (h : Pair r i j) (hr : r.Valid) (hx : ∀ i, 0 < x i)
    (hd : 0 ≤ d) (hc : ∀ a, a ≠ i → a ≠ j → x a ≤ d) :
    SomeMatch r x (atom i) (coefficient r * d) := by
  constructor
  · rw [dot_atom]
    exact h.jump hr hx hd hc
  intro a ha
  by_cases hi : a = i
  · rw [hi,sub_self]
    exact map_zero (row r)
  by_cases hj : a = j
  · rw [hj]; exact h.together hr
  exact (ha.not_ge ((hc a hi hj).trans (le_mul_of_one_le_left hd (coefficient_one r)))).elim

end Twins

end Traverse
end PMix.Fixed
