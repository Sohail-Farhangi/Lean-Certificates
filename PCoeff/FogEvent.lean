module

public import PCoeff.FogWindow

/-! # The bounded-ratio event survives independent rescaling -/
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


theorem duel_mul (p : Rows (Fin k)) (i j : Fin k) (z : Space k) (ht : 0 < t) :
    duel p i j (t • z) = t * duel p i j z := by
  simp only [duel,Suspend.up,dn,position_smul,mul_add,mul_min_of_nonneg _ _ ht.le,mul_neg]

theorem bounded_event (p : Rows (Fin k)) (w : Fin k) (R u : ℝ) :
    Event (bounded p w R u) := by
  refine ⟨bounded_meas ..,?_⟩
  intro x z s t hs ht
  have hh (i j) : duel p i j (t • z) * (s * x w) = s*t*(duel p i j z * x w) := by
    rw [duel_mul p i j z ht]
    ring
  simp only [bounded,mem_ofPred_eq,hh,area_scale,Pi.smul_apply,smul_eq_mul,
    mul_left_comm R s,mul_left_comm (R*u) (s*t),
    mul_le_mul_iff_right₀ hs,mul_le_mul_iff_right₀ (mul_pos hs ht)]

end Strand

end Hinge

end Prism
end PMix.Fixed
