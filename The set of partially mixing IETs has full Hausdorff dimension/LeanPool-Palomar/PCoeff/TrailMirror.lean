module

public import PCoeff.FogProduct

/-! # Replace a coordinate by the negative reading of a flag -/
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


def flipFlag (A : List (Fin k)) (m j : Fin k) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.id - ((readFlag A m) + LinearMap.proj j).smulRight (Pi.single j 1)

theorem flip_at (A : List (Fin k)) (m j i : Fin k) (z : Fin k → ℝ) :
    flipFlag A m j z i = if i = j then - position A z m else z i := by
  by_cases h : i = j
  · subst i
    simp [flipFlag,readFlag]
  simp [flipFlag,h]

theorem flip_twice (h : position A (Pi.single j 1) m = 1) :
    (flipFlag A m j).comp (flipFlag A m j) = LinearMap.id := by
  have hh : (readFlag A m) (Pi.single j 1) = 1 := h
  apply LinearMap.ext
  intro z
  change flipFlag A m j (flipFlag A m j z) = z
  have he : readFlag A m (flipFlag A m j z) = -z j := by
    change readFlag A m (z - ((readFlag A m z)+z j) • Pi.single j 1) = _
    rw [map_sub,map_smul,hh,smul_eq_mul]
    ring
  funext i
  rw [flip_at,flip_at]
  change position A (flipFlag A m j z) m = _ at he
  rw [he,neg_neg]
  split <;> simp_all

end Strand

end Hinge

end Prism
end PMix.Fixed
