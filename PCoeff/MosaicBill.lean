module

public import PCoeff.MosaicPrefix
public import PCoeff.MosaicWeight

/-! # Truncating the upper charge of the unprocessed letters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


def gate (p : Rows (Fin k)) (w : Fin k) (x : Fin k → ℝ) (d : ℝ) :=
  position p.top x w + d

def debt (p : Rows (Fin k)) (w : Fin k) (x v : Fin k → ℝ) (d : ℝ)
    (L : List (Fin k)) (j : Fin k) :=
  mass (lost p x v d) (tip p.bottom x j) -
    mass (lost p x v d) (if j ∈ L then gate p w x d else tip p.top x j)

def bill (p : Rows (Fin k)) (w : Fin k) (x z v : Fin k → ℝ) (d : ℝ)
    (L : List (Fin k)) := debt p w x v d L ⬝ᵥ z

theorem bill_nil (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (w : Fin k) (z v : Fin k → ℝ) (d : ℝ) :
    bill p w x z v d [] = height p z ⬝ᵥ x - value p x z v (-d) := by
  have hh := weight_compl (meas_good p x v (-d)) p hx z
  rw [← hh,value,add_sub_cancel_left]
  change _ = Edge.weight p x z (lost p x v d)
  rw [weight_formula hp hx (meas_lost p x v d),bill,dotProduct_comm,dotProduct]
  simp [debt]

end Mosaic

end PMix.Fixed
