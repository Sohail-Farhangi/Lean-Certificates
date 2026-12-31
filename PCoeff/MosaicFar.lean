module

public import PCoeff.MosaicStart

/-! # Beyond the first short interval the success set translates unchanged -/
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


theorem far (hx : ∀ i, 0 < x i) (hd : 0 ≤ d)
    (ht : t ∈ Ico (position p.top x i + d) (∑ j, x j)) (v : Fin k → ℝ) :
    t + spanLen (L++[w]) x ∈ good p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) (-d) ↔
    t ∈ good p x v (-d) := by
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx,rfl⟩
  have hs : position p.top (product ℝ l *ᵥ x) i = position p.top x i := by
    rw [h.front,ite_eq_right (List.nodup_cons.mp h.suffix).1,add_zero]
  have ha : t ∈ base x :=
    ⟨(add_nonneg (position_nonneg _ _ hx) hd).trans ht.1,ht.2⟩
  rw [← common h.walk h.rail.ok hw ha]
  symm
  apply good_top (i := i) h.rail.ok hw.positive
  · change first (-d) t ∈ Ico (position p.top (product ℝ l *ᵥ x) i)
      (tip p.top (product ℝ l *ᵥ x) i)
    rw [first,max_eq_right (neg_nonpos.mpr hd),sub_zero,hs,h.front_winner]
    exact ⟨(le_add_of_nonneg_right hd).trans ht.1,ht.2⟩
  · change Edge.last (-d) t ∈ Ico (position p.top (product ℝ l *ᵥ x) i)
      (tip p.top (product ℝ l *ᵥ x) i)
    rw [Edge.last,neg_neg,max_eq_left hd,hs,h.front_winner]
    exact ⟨le_sub_iff_add_le.mpr ht.1,(sub_le_self _ hd).trans_lt ht.2⟩
  rw [h.shift,h.span]

end Sweep

end Mosaic

end PMix.Fixed
