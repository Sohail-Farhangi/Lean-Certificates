module

public import PCoeff.MosaicStrip

/-! # Moving a path start into the newly added strip -/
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

namespace Sweep
variable (h : Sweep p w i L l)
include h


theorem inside (hx : ∀ i, 0 < x i)
    (ha : a ∈ Ico (tip p.top x i) (∑ j, x j)) :
    a ∈ piece p.top (product ℝ l *ᵥ x) i := by
  rw [piece,mem_Ico,h.front,ite_eq_right (List.nodup_cons.mp h.suffix).1,add_zero]
  have hh := h.front_winner x
  rw [tip,h.front,ite_eq_right (List.nodup_cons.mp h.suffix).1,add_zero] at hh
  rw [hh]
  exact ⟨(le_add_of_nonneg_right (hx i).le).trans ha.1,ha.2⟩

theorem span (x : Fin k → ℝ) :
    spanLen (L++[w]) (product ℝ l *ᵥ x) = spanLen (L++[w]) x :=
  spanLen_congr fun _ hj ↦ h.other (h.ne hj) _

theorem advance (hx : ∀ i, 0 < x i)
    (ha : a ∈ Ico (tip p.top x i) (∑ j, x j)) :
    p.iet (product ℝ l *ᵥ x) a = a + spanLen (L++[w]) x := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx,rfl⟩
  rw [h.rail.ok.iet_apply hw.positive (h.inside hx ha)]
  exact congrArg (a + ·) ((h.shift _).trans (h.span x))

theorem move_start (hx : ∀ i, 0 < x i)
    (ha : a ∈ Ico (tip p.top x i) (∑ j, x j)) (hb : b ∈ base x)
    (he : product ℝ l *ᵥ v = z + atom i) :
    Match p (product ℝ l *ᵥ x) z (a + spanLen (L++[w]) x) b ↔ Match p x v a b := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx,rfl⟩
  have ha' : a ∈ base x := ⟨le_trans (add_nonneg (position_nonneg _ _ hx) (hx i).le)
    ha.1,ha.2⟩
  have hne : p.iet (product ℝ l *ᵥ x) a ≠ b := by
    rw [h.advance hx ha]
    exact ne_of_gt (by linarith only [h.tail x,hb.2,ha.1])
  rw [← correspondence h.walk h.rail.ok hw ha' hb,he,first_letter h.rail.ok
    hw.positive (h.inside hx ha) hne,h.advance hx ha]

end Sweep

end Mosaic

end PMix.Fixed
