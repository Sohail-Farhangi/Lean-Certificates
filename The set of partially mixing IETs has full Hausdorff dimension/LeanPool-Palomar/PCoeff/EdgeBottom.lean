module

public import PCoeff.EdgeShift

/-! # The same transport for a bottom win -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


variable {s c : ℝ}

theorem good_bottom (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : first s t ∈ piece p.bottom x i) (hb : last s t ∈ piece p.bottom x i)
    (hc : c = -p.jump x i) :
    t ∈ good p x v s ↔ t+c ∈ good p x v s := by
  have ht (r : ℝ) (h : r ∈ piece p.bottom x i) : r+c ∈ piece p.top x i := by
    rw [hc,Rows.jump,piece,Set.mem_Ico]
    rw [piece,Set.mem_Ico] at h
    constructor <;> linarith
  have he := good_top (i:=i) (v:=v) (t:=t+c) (s:=s) hp hx
    (by rw [first_add]; exact ht _ ha) (by rw [last_add]; exact ht _ hb)
    (show -c = p.jump x i by rw [hc,neg_neg])
  rwa [add_neg_cancel_right,iff_comm] at he

end Edge

end PMix.Fixed
