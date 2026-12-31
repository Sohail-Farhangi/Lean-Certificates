module

public import PCoeff.EdgeCapped

/-! # One thin label has its final coefficient throughout the thin range -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



variable {s c d : ℝ} {v : Fin k → ℝ}


theorem single_thin (h : Walk p l q) (hy : ∀ o, 0 < y o)
    (hi : ∀ j, j ≠ i → |s| ≤ y j) (z : Fin k → ℝ) (hw : (product ℝ l *ᵥ y) i < |s|) :
    (product ℝ l *ᵥ z) i = z i := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he h ih =>
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hw ⊢
    by_cases h' : i = e.winner
    · subst i
      rw [Arrow.mul_winner] at hw
      have hu := (h.width_iff (x:=product ℝ l *ᵥ y)).mpr ⟨hy,rfl⟩
      exact (hw.not_ge ((hi _ he.1.symm).trans ((width_mono hu _).trans
        (le_add_of_nonneg_left (hu.positive _).le)))).elim
    rw [Arrow.mul_other _ _ h'] at hw ⊢
    exact ih hw

theorem tail_walk (h : Walk p l q) {w : List (Arrow (Fin k))} (hw : w <:+ l) :
    ∃ r, Walk r w q := by
  obtain ⟨b,rfl⟩ := hw
  induction b generalizing p with
  | nil => exact ⟨p,h⟩
  | cons e b ih =>
    cases h with
    | cons _ H => exact ih H

theorem thin_price (h : Walk p l q) (hy : ∀ o, 0 < y o)
    (hi : ∀ j, j ≠ i → |s| ≤ y j) (z : Fin k → ℝ) :
    Capped l y z s (Pi.single i |z i|) := by
  intro w hw j hj
  obtain ⟨r,hr⟩ := tail_walk h hw
  have hu := (hr.width_iff (x:=product ℝ w *ᵥ y)).mpr ⟨hy,rfl⟩
  have h' : j = i := Classical.byContradiction fun hh ↦ hj.not_ge ((hi _ hh).trans (width_mono hu _))
  subst j
  rw [single_thin hr hy hi z hj,Pi.single_eq_same]

end Edge
end PMix.Fixed
