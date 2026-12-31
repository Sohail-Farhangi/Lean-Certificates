module

public import PCoeff.PlumeGather

/-! # A unit column saves a dyadic factor in signed volume -/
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


theorem signed_save (hn : N₀ + f j + g m ≤ f m + g j)
    (h : D (Pi.single j 1) = 1)
    (Z : Set (Fin k → ℝ)) (hz : Z ⊆ chest (radius g f))
    (he : ∀ z ∈ Z, |D z| ≤ radius g f m) :
    volume (chest (radius f g) ×ˢ Z) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  have hsub : reflect j D '' Z ⊆ chest (smallerBox f g j N₀) := by
    rintro _ ⟨z,hz',rfl⟩
    rw [chest_in]
    intro i
    rw [reflect_at]
    split
    next h' =>
      subst i
      rw [abs_neg]
      exact (he _ hz').trans (radius_gap hn)
    next h' =>
      simpa only [smallerBox,ite_eq_right h',mul_one] using chest_in.mp (hz hz') i
  rw [← smaller_volume f g j N₀,Measure.volume_eq_prod,Measure.prod_prod,Measure.prod_prod,
    ← reflect_volume h Z]
  exact mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
