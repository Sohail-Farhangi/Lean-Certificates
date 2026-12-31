module

public import PCoeff.MoorTightness

/-! # Width control using the exterior areas -/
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

namespace Tight
variable (h : Tight p i j A R u x z)
include h


theorem horizontal (m) :
    |x m| * factorAt p i j x z m ≤ size (outer i j) R u m * x i := by
  rw [abs_of_pos (h.width m),factorAt,size]
  by_cases hm : m ∈ outer i j
  · simp only [ite_eq_left hm]
    have he : x m * (height p z m * x i / (height p z ⬝ᵥ x)) ≤ R*u*x i := by
      rw [← mul_div_assoc,div_le_iff₀ h.area]
      linarith only [mul_le_mul_of_nonneg_right (h.cost _ hm) (h.width i).le]
    split
    · exact he
    next hv =>
      rw [mul_max_of_nonneg _ _ (h.width m).le,mul_one]
      exact max_le (h.skirt _ hm hv) he
  rw [ite_eq_right hm,ite_eq_right hm,mul_one,mul_one]
  by_cases h₀ : m = i
  · subst m
    exact le_mul_of_one_le_left (h.width i).le h.unit
  have h₁ : m = j := by simpa [outer,h₀] using hm
  rw [h₁]
  exact h.cap

end Tight

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
