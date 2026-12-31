module

public import PCoeff.LayerOut
public import PCoeff.LoomBefore
public import PCoeff.LoomOrder

/-! # Cumulative counts along another path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}


def scan (P : Fin (n+1) → ℝ) (t : ℝ) := ∑ i, below t (P i)

theorem ofFn_count (I : Fin (n+1) → Fin k) :
    vector (List.ofFn I) = ∑ i, Pi.single (I i) (1:ℝ) := by
  funext j
  rw [vector_eq,Finset.sum_apply]
  simp [Pi.single_apply,eq_comm]

theorem jump_neg (p : Rows (Fin k)) (z : Fin k → ℝ) (j : Fin k) :
    p.jump z j = -(row p z j) := by
  change p.jump z j = -height p z j
  rw [Rows.jump,height_eq,Suspend.up,dn]; ring

theorem jump_scan (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hv : t ∈ piece p.top x j) :
    scan (p.iet x ∘ P) (p.iet x t) - scan P t = -(height p (vector (List.ofFn I)) j) := by
  change _ = -(row p _ j)
  rw [scan,scan,← Finset.sum_sub_distrib,ofFn_count,map_sum,Finset.sum_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ (change hp hx (ha i) hv).trans (jump_neg ..))

theorem flow_scan (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, P i ∈ piece p.top x (I i)) (hv : t ∈ piece p.top x j)
    (h : March (p.iet x) P d) (hd : 0 ≤ d) (he : p.iet x t ∉ Ico (P 0-d) (P 0)) :
    scan P (p.iet x t) - scan P t = -(height p (vector (List.ofFn I)) j) := by
  have hh : scan (p.iet x ∘ P) (p.iet x t) = scan P (p.iet x t) := h.sum_eq hd _ he
  rw [← hh,jump_scan hp hx ha hv]

end Thread

end Hinge

end Prism
end PMix.Fixed
