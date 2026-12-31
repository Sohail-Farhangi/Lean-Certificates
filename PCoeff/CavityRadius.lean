module

public import PCoeff.TrailCover

/-! # Balancing opposing dyadic scales on a residual coordinate -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Cavity
variable {f g : Fin k → ℕ} {N₀ : ℕ}


def radius (f g : Fin k → ℕ) (i : Fin k) := 8*(2:ℝ)^f i / 2^g i

def smallerBox (f g : Fin k → ℕ) (b : Fin k) (n : ℕ) (m : Fin k) :=
  radius g f m * if m = b then (1/2:ℝ)^n else 1

theorem smaller_volume (f g : Fin k → ℕ) (j : Fin k) (n : ℕ) :
    volume (chest (radius f g) ×ˢ chest (smallerBox f g j n)) =
      ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^n) := by
  rw [chest_pair (fun i ↦ by unfold radius; positivity)
    (fun i ↦ by unfold smallerBox radius; split <;> positivity)]
  have he (m : Fin k) : 4*(radius f g m * smallerBox f g j n m) =
      256 * (if m = j then (1/2:ℝ)^n else 1) := by
    unfold smallerBox radius
    field_simp
    ring
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp

theorem radius_gap (hn : N₀ + f j + g m ≤ f m + g j) :
    radius g f m ≤ smallerBox f g j N₀ j := by
  rw [smallerBox,ite_eq_left rfl,radius,radius,one_div,inv_pow]
  have hh := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  rw [pow_add,pow_add,pow_add] at hh
  field_simp
  linarith only [hh]

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
