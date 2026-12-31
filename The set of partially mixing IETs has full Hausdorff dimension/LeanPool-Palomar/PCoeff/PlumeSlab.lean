module

public import PCoeff.PlumeSaving

/-! # Slabs with a column at least as large as the target scale -/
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
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

theorem slab (hn : N₀ + f j + g m ≤ f m + g j)
    (ht : 0 < t) (h : t ≤ |D (Pi.single j 1)|)
    (Z : Set (Fin k → ℝ)) (hz : Z ⊆ chest (radius g f))
    (he : ∀ z ∈ Z, |D z| ≤ t * radius g f m) :
    volume (chest (radius f g) ×ˢ Z) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  let c := D (Pi.single j 1)
  have hc : 0 < |c| := ht.trans_le h
  have hd : (c⁻¹ • D) (Pi.single j 1) = 1 := inv_mul_cancel₀ (abs_pos.mp hc)
  apply signed_save hn hd Z hz
  intro z hv
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ hc]
  exact (he _ hv).trans (mul_le_mul_of_nonneg_right h (by unfold radius; positivity))

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
