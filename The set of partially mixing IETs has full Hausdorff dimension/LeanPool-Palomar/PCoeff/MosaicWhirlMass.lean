module

public import PCoeff.MosaicWhirl
public import PCoeff.MosaicLedger

/-! # Stability of pending comparisons under top rotations -/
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

namespace Whirl
variable (h : Whirl p q w l)
include h


theorem gate_mass (hx : ∀ i, 0 < x i) (hd : d ≤ x w) (v : Fin k → ℝ) (i : Fin k) :
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d) (gate p i (product ℝ l *ᵥ x) d) =
      mass (lost q x v d) (gate q i x d) := by
  rw [gate,h.front,gate]
  exact common_mass h.walk h.left.ok (h.walk.width_iff.mpr ⟨hx,rfl⟩)
    (by linarith only [h.right.top_le hx i,h.right.last_eq x,hd]) _ _

omit h in
theorem skip (hx : Prepared q w x v d L) (hi : i ∈ L) : i ≠ w := by
  rintro rfl
  linarith only [hx.pos i,hx.span,hx.small i hi]

theorem settled (hx : Prepared q w x v d L) :
    Prepared p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d L := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx.pos,rfl⟩
  refine ⟨hw.positive,hx.nonneg,hx.span.trans (width_mono hw _),?_,?_,
    fun j hj ↦ (hx.long j hj).trans (width_mono hw _)⟩
  · intro j hj
    rw [h.other (skip hx hj)]
    exact hx.small _ hj
  · intro j hj
    rw [quiet,h.gate_mass hx.pos hx.short,h.gate_mass hx.pos hx.short]
    exact hx.calm j hj

theorem missed (hx : Prepared q w x v d L) (hi : i ∈ L) :
    fault p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d i = fault q x v d i := by
  rw [fault,fault,h.other (skip hx hi)]
  refine share_congr fun a ha ↦ not_congr (h.turns hx.pos hx.span (skip hx hi)
    ⟨(hx.pos i).le.trans ha.1,ha.2⟩ v)

end Whirl

end Mosaic

end PMix.Fixed
