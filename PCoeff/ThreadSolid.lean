module

public import PCoeff.ThreadPass

/-! # One-cycle data remain indecomposable under a contraction -/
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


theorem cancel_step (he : Step p e q) (h : e.matrix ℝ *ᵥ x = e.matrix ℝ *ᵥ y) : x = y := by
  have H : Walk p [e] q := .cons he (.nil _)
  have hh : product ℝ [e] *ᵥ x = product ℝ [e] *ᵥ y := by
    simpa [product] using h
  have ht := congrArg (undo [e]) hh
  rwa [cancel' H,cancel' H] at ht

theorem Solid.back (h : Solid p (e.matrix ℝ *ᵥ x)) (he : Step p e q) (hp : p.Valid) :
    Solid q x := by
  intro C hC hh
  have H := h (lift e C) (by rw [lift_size,hC]) ((pass he hp).mpr hh)
  rw [lift_count] at H
  rcases H with g|g
  · exact Or.inl (cancel_step he (g.trans (mulVec_zero _).symm))
  exact Or.inr (cancel_step he g)

structure Pair (p : Rows (Fin k)) (C : Fin k → List Bool) : Prop where
  agree : Agree p C
  solid : ∀ b, Solid p (count b C)
  kernel : height p (count true C - count false C) = 0
  apart : count true C ≠ count false C

theorem Pair.back (h : Pair p (lift e C)) (he : Step p e q) (hp : p.Valid) :
    Pair q C := by
  refine ⟨(pass he hp).mp h.agree,fun b ↦ ?_,?_,?_⟩
  · exact Solid.back (by rw [← lift_count]; exact h.solid b) he hp
  · have hh := h.kernel
    rw [lift_count,lift_count,← mulVec_sub] at hh
    rw [height_step (signed he hp _),hh,zero_vecMul]
  intro hh
  exact h.apart (by rw [lift_count,lift_count,hh])

end Thread

end Hinge

end Prism
end PMix.Fixed
