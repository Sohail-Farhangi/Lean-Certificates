module

public import PCoeff.MosaicBill
public import PCoeff.MosaicPush

/-! # Separating the single moving discontinuity from other labels -/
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


theorem two_masses (hx : ∀ i, 0 < x i) (hj : j ≠ i) (v : Fin k → ℝ) (d : ℝ) :
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
      (tip p.bottom (product ℝ l *ᵥ x) j) =
    mass (lost p x v d) (tip p.bottom x j) := by
  rw [tip,h.head,h.other hj]
  exact common_mass h.walk h.rail.ok (h.walk.width_iff.mpr ⟨hx,rfl⟩)
    (tip_le h.rail.ok.2.1 (fun b ↦ (h.rail.ok.2.2 b).2) hx j) v d

theorem winner_debt (hx : ∀ i, 0 < x i) (v : Fin k → ℝ) (d : ℝ) :
    debt p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d L i =
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
      (∑ a, (product ℝ l *ᵥ x) a) - mass (lost p x v d) (∑ a, x a) := by
  have hi : i ∉ L := fun hi ↦ h.ne (List.mem_append_left _ hi) rfl
  rw [debt,ite_eq_right hi,h.rear,h.front_winner]
  rw [common_mass h.walk h.rail.ok (h.walk.width_iff.mpr ⟨hx,rfl⟩)
    (le_refl (∑ a, x a)) v d]

end Sweep

end Mosaic

end PMix.Fixed
