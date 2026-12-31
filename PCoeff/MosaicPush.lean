module

public import PCoeff.MosaicFar
public import PCoeff.MosaicTranslate
public import PCoeff.MosaicPrefix

/-! # The charge at the moving cut -/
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


theorem push_mass (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (hD : d ≤ x w)
    (v : Fin k → ℝ) :
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
      (∑ j, (product ℝ l *ᵥ x) j) -
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
      (position p.top (product ℝ l *ᵥ x) w + d) =
    mass (lost p x v d) (∑ j, x j) - mass (lost p x v d) (position p.top x w + d) := by
  rw [h.total,h.front,ite_eq_left (by simp : w ∈ L++[w]),add_right_comm _ (spanLen _ x) d]
  apply drift (meas_lost ..) (meas_lost ..) (add_nonneg (position_nonneg _ _ hx) hd)
    (spanLen_nonneg _ hx) (by linarith only [h.rail.last_eq x,hD])
  exact fun t ht ↦ not_congr (h.far hx hd
    ⟨le_trans (add_le_add_left (h.rail.top_le hx i) d) ht.1,ht.2⟩ v)

end Sweep

end Mosaic

end PMix.Fixed
