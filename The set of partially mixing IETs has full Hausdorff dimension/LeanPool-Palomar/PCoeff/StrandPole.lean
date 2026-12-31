module

public import PCoeff.StrandVector

/-! # A common formula for the time and displacement of a multiple -/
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


def pole (l : List (Arrow (Fin k))) (w : Fin k) :=
  product ℝ l *ᵥ Pi.single w (1:ℝ)

theorem pole_jump (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X) (w : Fin k) :
    p.jump x ⬝ᵥ pole l w = q.jump X w := by
  rw [pole,(h.width_iff.mp hw).2,transport_jump h hp,dotProduct_single,mul_one]

theorem measured (hp : p.Valid) (he : height p v = height p (c • y)) (x z : Fin k → ℝ) :
    p.jump x ⬝ᵥ v = c * (p.jump x ⬝ᵥ y) ∧
      height p z ⬝ᵥ v = c * (height p z ⬝ᵥ y) := by
  have hh : height p (v - c • y) = 0 := by
    change row p _ = 0
    rw [map_sub,sub_eq_zero]
    exact he
  rw [jump_eq hp hh,roof_eq hp hh,dotProduct_smul,dotProduct_smul]
  exact ⟨rfl,rfl⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
