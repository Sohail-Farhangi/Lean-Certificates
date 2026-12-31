module

public import PCoeff.FogPrice

/-! # Uniform bounds at any common lower scale -/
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


theorem cap_height (hz : z ∈ cone p) (ha : height p z ⬝ᵥ x ≤ 1) (hd : 0 < d)
    (hx : ∀ i, d ≤ x i) (i : Fin k) : height p z i ≤ 1 / d := by
  apply (le_div_iff₀ hd).mpr
  refine (mul_le_mul_of_nonneg_left (hx i) (height_nn hz i)).trans ?_
  exact (Finset.single_le_sum (f:=fun j ↦ height p z j * x j)
    (fun j _ ↦ mul_nonneg (height_nn hz j) (hd.le.trans (hx j))) (Finset.mem_univ i)).trans ha

theorem Scarce.mono (h : Scarce p z d) (hd : d ≤ b) : Scarce p z b :=
  fun i j hi ↦ (h i j hi).trans hd

end Strand

end Hinge

end Prism
end PMix.Fixed
