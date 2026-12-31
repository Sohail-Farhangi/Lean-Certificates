module

public import PCoeff.MosaicGeometry

/-! # Promoted labels and the location of the newly added strip -/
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


theorem ne (hj : j ∈ L++[w]) : j ≠ i :=
  fun he ↦ (List.nodup_cons.mp h.suffix).1 (he ▸ hj)

theorem win_ne : w ≠ i := h.ne (by simp)

omit h in
theorem depth (hx : ∀ i, 0 < x i) : x w ≤ spanLen (L++[w]) x := by
  rw [spanLen_append]
  simpa [spanLen] using (show x w ≤ spanLen L x + x w from le_add_of_nonneg_left (spanLen_nonneg L hx))

theorem front_winner (x : Fin k → ℝ) :
    tip p.top (product ℝ l *ᵥ x) i = ∑ j, x j := by
  rw [← h.tail x,tip,h.front,ite_eq_right (List.nodup_cons.mp h.suffix).1,add_zero,h.shear,tip]
  simp [atom,add_assoc]

theorem front_after (hj : j ∈ L++[w]) (x : Fin k → ℝ) :
    tip p.top (product ℝ l *ᵥ x) j = tip p.top x j + spanLen (L++[w]) x := by
  rw [tip,h.front,ite_eq_left hj,h.other (h.ne hj),tip]
  ring

theorem promoted (hx : ∀ i, 0 < x i) (hj : j ∈ L++[w]) :
    tip p.top x i ≤ position p.top x j := by
  obtain ⟨U,ht⟩ := h.before
  have hn := h.rail.ok.1
  rw [ht] at hn
  have hi : i ∉ U := fun he ↦ hn.disjoint he List.mem_cons_self
  have hu : j ∉ U := fun he ↦ hn.disjoint he (List.mem_cons_of_mem _ hj)
  rw [tip,ht,position_at _ _ hi,position_out _ _ hu,position,ite_eq_right (h.ne hj)]
  linarith [position_nonneg (L++[w]) j hx]

end Sweep

end Mosaic

end PMix.Fixed
