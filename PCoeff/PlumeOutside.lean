module

public import PCoeff.PlumePanel
public import PCoeff.PlumeSaving

/-! # Total-sum savings in the exterior tail -/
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

theorem outside (p : Rows (Fin k)) (t : ℝ) (hm : m ∈ P.rest) (hf : f m = 0)
    (hw : f P.win = 0) (hg : g P.win = 0) (hh : N₀ ≤ g m) :
    volume (P.panel p t f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  have hn : N₀ + f m + g P.win ≤ f P.win + g m := by omega
  have hd : gather P.rest (Pi.single m 1) = 1 := by rw [gather_single,ite_eq_left hm]
  have hsub : P.panel p t f g ⊆ chest (radius f g) ×ˢ P.levels p t f g :=
    fun _ h ↦ ⟨h.1.1,h.2⟩
  refine (measure_mono hsub).trans (signed_save hn hd _ (fun _ h ↦ h.1) ?_)
  intro z hz
  simpa [radius,hw,hg] using hz.2.1

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
