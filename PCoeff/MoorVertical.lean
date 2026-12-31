module

public import PCoeff.MoorFactor
public import PCoeff.CavityWinning

/-! # Vertical bounds after rescaling -/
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


theorem lift {t : ℝ} (hm : m ∈ outer i j) (ht : |t| ≤ height p z m) :
    |t| * x i ≤ R * factorAt p i j x z m * (height p z ⬝ᵥ x) := by
  exact (mul_le_mul_of_nonneg_right ht (h.width i).le).trans ((h.cover hm).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (h.positive m).le h.unit) h.area.le))

theorem outside {t : ℝ} (hm : ¬ InteriorAt p i j m)
    (ht : |t| * x i ≤ R * (height p z ⬝ᵥ x)) :
    |t| * x i ≤ R * factorAt p i j x z m * (height p z ⬝ᵥ x) :=
  ht.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans h.unit)
    (above_one hm)) h.area.le)

theorem vertical (m) :
    |z m| * x i ≤ R * factorAt p i j x z m * (height p z ⬝ᵥ x) := by
  by_cases hm : m ∈ outer i j
  · exact h.lift hm (h.post m hm)
  apply h.outside (fun hh ↦ hm hh.1)
  by_cases hi : m = i
  · subst m; exact h.one
  rw [show m = j by simpa [outer,hi] using hm]
  exact h.two

end Tight

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
