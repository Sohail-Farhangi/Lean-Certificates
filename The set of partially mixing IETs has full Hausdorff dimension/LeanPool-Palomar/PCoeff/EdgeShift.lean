module

public import PCoeff.EdgeCycle
public import PCoeff.EdgeGood

/-! # Transport both endpoints on the same winning branch -/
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

theorem first_add (s t c : ℝ) : first s (t+c) = first s t+c := by unfold first; ring
theorem last_add (s t c : ℝ) : last s (t+c) = last s t+c := by unfold last; ring

theorem good_top (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : first s t ∈ piece p.top x i) (hb : last s t ∈ piece p.top x i)
    (hc : c = p.jump x i) :
    t ∈ good p x v s ↔ t+c ∈ good p x v s := by
  have ht (r : ℝ) (h : r ∈ piece p.top x i) : r+c = p.iet x r := by
    rw [hc]
    exact (hp.iet_apply hx h).symm
  have hh := piece_subset_base hp.1 (fun i ↦ (hp.2.2 i).1) hx i
  simp only [good,Set.mem_ofPred_eq,first_add,last_add,ht _ ha,ht _ hb,hh ha,hh hb,hp.iet_mem hx ha,
    hp.iet_mem hx hb,true_and]
  exact cycle hp hx ha hb

end Edge

end PMix.Fixed
