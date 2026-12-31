module

public import PCoeff.MosaicPad
public import PCoeff.MosaicIdentification

/-! # The complete prefix score at any recognized mark -/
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

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem Pad.exact_loss (H : Pad p w l) (h : Axis p o w A B)
    (hx : ∀ i, 0 < x i) (hm : 0 < m) (hD : 2 * (m * period p w x) ≤ x w)
    (hv : height p (laps w m - v) = 0) (y : Fin k → ℝ) :
    Pencil.loss p (product ℝ l *ᵥ v) (product ℝ l *ᵥ x) y =
      m * penalty p o w x (undo l y) := by
  have ha := H.expand h hx hm rfl hD hv (undo l y)
  have he : p.jump x ⬝ᵥ v = -(m * period p w x) := by
    rw [← jump_eq h.1 hv,laps,dotProduct_smul,smul_eq_mul,dot_atom,(rail_of h).jump,mul_neg]
  rw [cancel H.walk] at ha
  rw [Pencil.loss,transport_area H.walk h.1,transport_jump H.walk h.1,he]
  exact ha

theorem Pad.first_loss (H : Pad p w l) (h : Axis p o w A B)
    (hx : ∀ i, 0 < x i) (hd : 2 * period p w x ≤ x w) (y : Fin k → ℝ) :
    Pencil.loss p (product ℝ l *ᵥ atom w) (product ℝ l *ᵥ x) y =
      penalty p o w x (undo l y) := by
  have hv : height p (laps w 1 - laps w 1) = 0 := by
    rw [sub_self,← applied,zero_vecMul]
  simpa [laps] using H.exact_loss h hx Nat.one_pos (by simpa using hd) hv y

end Mosaic

end PMix.Fixed
