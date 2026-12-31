module

public import PCoeff.PlumePanel
public import PCoeff.PlumeSaving

/-! # A narrowest width controls tails within the rare block -/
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

namespace Plan
variable (P : Plan k)

theorem inner (p : Rows (Fin k)) (t : ℝ) (hm : m ∈ P.rare) (hf : f m = 0)
    (hg : g P.pivot = 0) (hh : N₀ ≤ g m) :
    volume (P.panel p t f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  have hn : N₀ + g P.pivot + f m ≤ g m + f P.pivot := by omega
  have hc : P.widths f g ⊆ chest (smallerBox g f P.pivot N₀) := by
    intro x hx
    rw [chest_in]
    intro l
    by_cases h : l = P.pivot
    · subst l; exact (hx.2 m hm).trans (radius_gap hn)
    simpa only [smallerBox,ite_eq_right h,mul_one] using chest_in.mp hx.1 l
  rw [← smaller_volume g f P.pivot N₀,panel,Measure.volume_eq_prod,
    Measure.prod_prod,Measure.prod_prod,mul_comm]
  exact mul_le_mul' (measure_mono (fun _ h ↦ h.1)) (measure_mono hc)

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
