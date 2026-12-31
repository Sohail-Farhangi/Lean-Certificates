module

public import PCoeff.EdgeRetime

/-! # Two translated successes force agreement of the jumps -/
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


variable {c : ℝ}

theorem overlap (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x j)
    (h : Match p x v a b) (h' : Match p x v (a+c) (b+c))
    (he : Balanced p i j) : c = p.jump x i ↔ c = p.jump x j := by
  obtain ⟨z,hz,he⟩ := he
  obtain ⟨u,hu,hu'⟩ := retime hp hx ha hb h he
  obtain ⟨w,_,hw,hv⟩ := h'
  have hh : cost (height p z) u = cost (height p z) w :=
    hu'.trans (roof_eq hp hv z).symm
  rw [hp.iet_apply hx ha,hp.iet_apply hx hb] at hu
  change follows p x u (a + p.jump x i) (b + p.jump x j) at hu
  constructor
  · intro h
    rw [h] at hw
    rw [h]
    exact add_left_cancel (end_unique hp hx hz hu hw hh).symm
  intro h
  rw [h] at hw
  rw [h]
  exact add_left_cancel (start_unique hp hx hz hu hw hh).symm

theorem good_pair (ha : t ∈ good p x v s) (hb : t+c ∈ good p x v s) :
    Match p x v (first s t) (last s t) ∧ Match p x v (first s t+c) (last s t+c) := by
  have h := hb.2.2
  rw [first_add,last_add] at h
  exact ⟨ha.2.2,h⟩

end Edge

end PMix.Fixed
