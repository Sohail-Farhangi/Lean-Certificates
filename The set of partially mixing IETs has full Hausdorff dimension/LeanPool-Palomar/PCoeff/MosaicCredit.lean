module

public import PCoeff.MosaicQuiet

/-! # Credit for the single short comparison interval -/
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


def fault (p : Rows (Fin k)) (x v : Fin k → ℝ) (d : ℝ) (i : Fin k) :=
  share {a | ¬ turn p x v d i a} (Ico (x i) d)

def quiet (p : Rows (Fin k)) (w : Fin k) (x v : Fin k → ℝ) (d : ℝ) (i : Fin k) :=
  mass (lost p x v d) (gate p i x d) = mass (lost p x v d) (gate p w x d)

namespace Sweep
variable (h : Sweep p w i L l)
include h

theorem credit (hx : ∀ i, 0 < x i) (hd : x i ≤ d) (hD : d ≤ x w)
    (hq : quiet p w x v d i) :
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
        (gate p w (product ℝ l *ᵥ x) d) - mass (lost p x v d) (∑ a, x a) =
      fault p x v d i := by
  let u := position p.top x i + spanLen (L++[w]) x
  have he := h.quiet_tail hx ((hx i).le.trans hd) hD (a := gate p i x d) le_rfl
    (add_le_add_left (h.rail.top_le hx i) d) hq
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx,rfl⟩
  have hr := common_mass h.walk h.rail.ok hw (le_refl (∑ a, x a)) v d
  have h₁ : (∑ a, x a) = x i + u := by
    unfold u
    rw [← h.tail x,tip]; ring
  have h₂ : gate p i x d + spanLen (L++[w]) x = d + u := by unfold u gate; ring
  rw [← he,← hr,h₁,h₂,mass_diff (meas_lost ..)
    (by rw [← h₁]; exact Finset.sum_nonneg fun a _ ↦ (hx a).le) (by gcongr)]
  unfold fault
  apply translate
  intro a ha
  rw [show a + u = position p.top x i + a + spanLen (L++[w]) x by unfold u; ring]
  exact not_congr (h.loss_turn hx hD ha)

end Sweep

end Mosaic

end PMix.Fixed
