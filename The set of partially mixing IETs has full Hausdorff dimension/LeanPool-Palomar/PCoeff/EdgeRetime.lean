module

public import PCoeff.EdgeUnique
public import PCoeff.EdgeBalanceTest

/-! # Cycling across two different branches of the same test height -/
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

variable {s : ℝ} {L : List (Fin k)}


theorem retime (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x j)
    (h : Match p x v a b) (hz : height p z i = height p z j) :
    ∃ w, follows p x w (p.iet x a) (p.iet x b) ∧ cost (height p z) w = height p z ⬝ᵥ v := by
  obtain ⟨w,hw,hf,hv⟩ := h
  cases w with
  | nil => contradiction
  | cons l w =>
    rw [follows] at hf
    have he := piece_unique hx ha hf.1 (hp.2.2 i).1 (hp.2.2 l).1
    subst l
    refine ⟨w++[j],follow_add hf.2 ?_,?_⟩
    · rw [follows,follows]; exact ⟨hb,rfl⟩
    rw [cost_add,cost_one,← hz,← roof_eq hp hv,show i::w = [i]++w from rfl]
    change _ = cost _ _
    rw [cost_add,cost_one,add_comm]

end Edge

end PMix.Fixed
