module

public import PCoeff.StrandHit

/-! # The winning column is unchanged on removing the final victory -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}


theorem fixed (h : Step p e q) : e.matrix ℝ *ᵥ Pi.single e.winner 1 = Pi.single e.winner 1 := by
  funext i
  rcases eq_or_ne i e.winner with rfl|he
  · rw [Arrow.mul_winner,Pi.single_eq_of_ne h.1.symm,add_zero]
  rw [Arrow.mul_other _ _ he]

theorem snoc (h : Step p e q) (M : List (Arrow (Fin k))) :
    pole M e.winner = pole (M++[e]) e.winner := by
  rw [pole,pole,product_append,← mulVec_mulVec,
    show product ℝ [e] = e.matrix ℝ by simp [product],fixed h]

theorem front (h : Walk p M r) (he : Step r e q) (hw : Widths (M++[e]) x X) :
    Widths M x (e.matrix ℝ *ᵥ X) := by
  have hh : Walk p (M++[e]) q := h.append (.cons he (.nil _))
  obtain ⟨hX,hx⟩ := hh.width_iff.mp hw
  apply h.width_iff.mpr
  rw [product_append,← mulVec_mulVec,show product ℝ [e] = e.matrix ℝ by simp [product]] at hx
  exact ⟨e.mul_positive hX,hx⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
