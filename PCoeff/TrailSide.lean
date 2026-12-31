module

public import PCoeff.TrailChest

/-! # Reduction of one vertical radius by a dyadic factor -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

variable {f : Fin k → ℕ} {N₀ : ℕ}


def longSide (f : Fin k → ℕ) (m : Fin k) := 2*(2:ℝ)^f m

def shortSide (R : ℝ) (f : Fin k → ℕ) (m : Fin k) := R/(2:ℝ)^f m

def narrowSide (R : ℝ) (f : Fin k → ℕ) (b : Fin k) (n : ℕ) (m : Fin k) :=
  shortSide R f m * if m = b then (1/2:ℝ)^n else 1

theorem smaller (hm : N₀ + f j ≤ f m) (hr : 0 ≤ R) :
    shortSide R f m ≤ narrowSide R f j N₀ j := by
  have ht := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm
  rw [narrowSide,ite_eq_left rfl,shortSide,shortSide,one_div,inv_pow]
  refine (div_le_div_of_nonneg_left hr (by positivity) ht).trans_eq ?_
  rw [pow_add]
  field_simp

theorem narrow_volume (hr : 0 ≤ R) (f : Fin k → ℕ) (j : Fin k) (n : ℕ) :
    volume (chest (longSide f) ×ˢ chest (narrowSide R f j n)) =
      ENNReal.ofReal ((8*R)^k*(1/2:ℝ)^n) := by
  rw [chest_pair (fun i ↦ by unfold longSide; positivity)
    (fun i ↦ by unfold narrowSide shortSide; split <;> positivity)]
  have he (m : Fin k) : 4*(longSide f m*narrowSide R f j n m) =
      8*R * (if m = j then (1/2:ℝ)^n else 1) := by
    unfold longSide narrowSide shortSide
    field_simp
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

end Strand

end Hinge

end Prism
end PMix.Fixed
