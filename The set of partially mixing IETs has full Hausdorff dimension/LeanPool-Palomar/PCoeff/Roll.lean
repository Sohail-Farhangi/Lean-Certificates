module

public import PCoeff.ClockOffset
public import PCoeff.EntryOrder
public import PCoeff.PositiveCut
public import PMix.Contraction

/-! # Transposed projective products evolve positive rows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open PMix.SectionMap
variable {c d : ℝ}


def dual (l : List (Arrow (Fin k))) := (product ℝ l)ᵀ
def roll (l : List (Arrow (Fin k))) := project (dual l)

theorem dual_nn (l : List (Arrow (Fin k))) (i j : Fin k) : 0 ≤ dual l i j :=
  (Order.entry_grow _ _ _).1

theorem dual_col (l : List (Arrow (Fin k))) (j : Fin k) : 0 < ∑ i, dual l i j :=
  (zero_lt_one.trans_le ((Order.entry_grow l j j).2 rfl)).trans_le
    (single_le_sum (f:=fun i ↦ dual l i j) (fun i _ ↦ dual_nn l i j) (mem_univ j))

theorem roll_mem (l : List (Arrow (Fin k))) (hx : x ∈ simplex k) :
    roll l x ∈ simplex k := mapsTo_project (dual_nn l) (dual_col l) hx

theorem dual_positive (h : Walk p l q) : PositiveColumns (dual l) :=
  ⟨dual_nn _,dual_col _,by rw [dual,det_transpose,h.det_product,abs_one]⟩

theorem roll_append (h : Walk p l q) (hx : x ∈ simplex k) (v : List (Arrow (Fin k))) :
    roll (l++v) x = roll v (roll l x) := by
  have he : dual (l++v) = dual v * dual l := by
    rw [dual,product_append,transpose_mul]
    rfl
  rw [roll,he]
  exact ((dual_positive h).compose hx).symm

theorem roll_nil (hx : x ∈ simplex k) : roll [] x = x := by
  simp [roll,dual,product,project,mass,hx.2]

end Clock

end PMix.Fixed
