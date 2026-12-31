module

public import PCoeff.MoorCapture

/-! # Row prefixes that replace the two distinguished coordinates -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}


def InteriorAt (p : Rows (Fin k)) (i j m : Fin k) :=
  m ∈ outer i j ∧
  readFlag p.bottom m (Pi.single i 1) = 1 ∧ readFlag p.bottom m (Pi.single j 1) = 0 ∧
  readFlag p.top m (Pi.single j 1) = 1 ∧ readFlag p.top m (Pi.single i 1) = 0

theorem free_of_zero (h : D (Pi.single i 1) = 0) : Free D {i} := by
  intro v z hh
  have he : v = z + (v i - z i) • Pi.single i 1 := by
    ext m
    by_cases hm : m = i
    · subst m; simp
    simp [hm,hh m (by simp [hm])]
  conv_lhs => rw [he,map_add,map_smul,h,smul_zero,add_zero]

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
