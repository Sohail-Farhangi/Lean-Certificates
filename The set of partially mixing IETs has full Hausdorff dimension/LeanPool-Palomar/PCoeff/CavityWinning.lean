module

public import PCoeff.CavityCover
public import PCoeff.TwinGauge

/-! # Height and prefix controls in the winning width gauge -/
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

open Dock Return PMix.Marker Radial


theorem winning_cap (hx : ∀ m, 0 < x m) (hz : z ∈ cone p)
    (hu : height p z ⬝ᵥ x ≤ 1) (hi : 1 < x i) : height p z i ≤ 1 :=
  (le_mul_of_one_le_right (height_nn hz i) hi.le).trans
    ((Finset.single_le_sum (f:=fun j ↦ height p z j * x j)
      (fun j _ ↦ mul_nonneg (height_nn hz j) (hx j).le) (Finset.mem_univ i)).trans hu)

theorem prefix_le (hz : z ∈ cone p) (m : Fin k) :
    |position p.top z m| ≤ height p z m ∧ |position p.bottom z m| ≤ height p z m := by
  have ht : 0 ≤ position p.top z m := hz.1 m
  have hb : 0 ≤ -position p.bottom z m := hz.2 m
  rw [abs_of_nonneg ht,abs_of_nonpos (neg_nonneg.mp hb),height_eq,dn]
  exact ⟨le_add_of_nonneg_right hb,le_add_of_nonneg_left ht⟩

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
