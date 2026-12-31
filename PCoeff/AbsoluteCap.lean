module

public import PCoeff.AbsoluteDirections
public import PCoeff.TourRay

/-! # Lifting loops to an explicit ratio in the quotient -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order
variable {a b : Fin k} {L R : List (Fin k)}


theorem down_bend (hp : p.Valid) (i : Fin k) (t : ℝ) (X : Square k) :
    B.down (bend (form p) (axis i) t * X) = bend B.symp (B.dir i) t * B.down X := by
  rw [down,down,← Matrix.mul_assoc,B.bend_map hp]
  simp only [Matrix.mul_assoc]

theorem down_cap (h : Axis p a b L R) :
    ∃ l, Walk p l p ∧ product ℝ l = cap p b := by
  obtain ⟨l,hl,he⟩ := h.top_ray 1
  exact ⟨l,hl,by rw [he,Nat.cast_one]; rfl⟩

theorem cap_move (h : Axis p a b L R) :
    B.down (cap p b) *ᵥ B.dir a = B.dir a + B.dir b := by
  obtain ⟨l,hl,he⟩ := down_cap h
  have hh := descends_walk h.1 hl
  rw [he] at hh
  rw [dir,mulVec_mulVec,B.intertwine hh,← mulVec_mulVec,h.cap_axis,mulVec_add]
  rfl

theorem cap_preserves (h : Axis p a b L R) :
    (B.down (cap p b))ᵀ * B.symp * B.down (cap p b) = B.symp := by
  obtain ⟨l,hl,he⟩ := down_cap h
  rw [← he]
  exact B.symp_down h.1 (walk_form h.1 hl)

end Frame

end Absolute

end PMix.Fixed
