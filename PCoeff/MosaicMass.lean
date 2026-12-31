module

public import PCoeff.MosaicRail
public import PCoeff.EdgeCompl

/-! # Cumulative measure and the endpoint form of the score -/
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


def mass (G : Set ℝ) (a : ℝ) := share G (Ico 0 a)

def tip (L : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) := position L x i + x i

theorem mass_zero (G : Set ℝ) : mass G 0 = 0 := by simp [mass,share]

theorem mass_diff (hg : MeasurableSet G) (ha : 0 ≤ a) (hb : a ≤ b) :
    mass G b - mass G a = share G (Ico a b) := by
  have h := share_ico (a := 0) (b := a) (c := b) hg
  rw [Ico_union_Ico_eq_Ico ha hb] at h
  exact sub_eq_of_eq_add' h

theorem share_congr {I : Set ℝ} (h : ∀ t ∈ I, t ∈ G ↔ t ∈ F) :
    share G I = share F I := by
  have he : G ∩ I = F ∩ I := by
    ext t
    exact and_congr_left (h t)
  rw [share,share,he]

theorem mass_piece (hg : MeasurableSet G) (hx : ∀ i, 0 < x i) (L : List (Fin k)) (i) :
    share G (piece L x i) = mass G (tip L x i) - mass G (position L x i) :=
  (mass_diff hg (position_nonneg _ _ hx) (le_add_of_nonneg_right (hx i).le)).symm

end Mosaic

end PMix.Fixed
