module

public import PCoeff.CavitySmall

/-! # The compacted event in the two rescaling variables -/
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


theorem compacted_event (p : Rows (Fin k)) (i : Fin k) (u : ℝ) :
    Dock.Event (compacted p i u) := by
  refine ⟨compacted_meas ..,?_⟩
  intro x z s t hs ht
  have hw (m) : height p (t • z) m * (s * x m) = s*t*(height p z m * x m) := by
    rw [show height p (t • z) = t • height p z from map_smul (row p) _ _,
      Pi.smul_apply,smul_eq_mul]
    ring
  have hz (m) : |t*z m| * (s * x m) = s*t*(|z m| * x m) := by
    rw [abs_mul,abs_of_pos ht]
    ring
  simp only [compacted,mem_ofPred_eq,area_scale,Pi.smul_apply,smul_eq_mul,
    hw,hz,mul_left_comm u (s*t),mul_le_mul_iff_right₀ (mul_pos hs ht)]
  simp only [show height p (t • z) = t • height p z from map_smul (row p) _ _,
    Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,mul_le_mul_iff_right₀ ht]

end Cavity

end Strand

end Hinge

end Prism
end PMix.Fixed
