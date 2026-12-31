module

public import PCoeff.CavityCloud

/-! # Replacing one coordinate by a linear measurement -/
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

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
abbrev ProbeSpace (k : ℕ) := (Fin k → ℝ) →ₗ[ℝ] ℝ


def reflect (j : Fin k) (D : ProbeSpace k) :=
  LinearMap.id - (D + LinearMap.proj j).smulRight (Pi.single j 1)

theorem reflect_at (j : Fin k) (D : ProbeSpace k) (z : Fin k → ℝ) (m : Fin k) :
    reflect j D z m = if m = j then - D z else z m := by
  by_cases h : m = j
  · subst m; simp [reflect]
  simp [reflect,h]

theorem involution {D : ProbeSpace k} (hd : D (Pi.single j 1) = 1) :
    (reflect j D).comp (reflect j D) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  change reflect j D (reflect j D z) = z
  have he : D (reflect j D z) = -z j := by
    change D (z - (D z + z j) • Pi.single j 1) = _
    rw [map_sub,map_smul,hd,smul_eq_mul]
    ring
  funext m
  rw [reflect_at,reflect_at,he,neg_neg]
  split <;> simp_all

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
