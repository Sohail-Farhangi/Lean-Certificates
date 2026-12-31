module

public import PCoeff.PlumePanel
public import PCoeff.PlumeSlab
public import PCoeff.PlumeCross

/-! # Uniform gain from one large width -/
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

theorem gate (ht : 0 < t) (hu : t ≤ 1) (hn : A.Nodup) (hc : ∀ j, j ∈ A)
    (hf : f P.pivot = 0) (hh : N₀ + f j ≤ f m) (hg : g m = 0)
    (he : position A (Pi.single j 1) m = 1)
    (hz : ∀ z ∈ P.levels p t f g, |position A (P.lift t z) m| ≤ t * radius g f m) :
    volume (P.panel p t f g) ≤ ENNReal.ofReal ((256:ℝ)^k*(1/2:ℝ)^N₀) := by
  have ha := (Shape.rank0 hn (x:=0) (fun _ ↦ le_rfl) (hc P.pivot) (hc m)).imp_right And.left
  obtain ⟨l,hl,hd⟩ := P.good_column (D:=readFlag A m) ht hu hf (le_rfl : f j ≤ f j) ha he
  have hm : N₀ + f l + g m ≤ f m + g l := by omega
  have hsub : P.panel p t f g ⊆ chest (radius f g) ×ˢ P.levels p t f g :=
    fun _ h ↦ ⟨h.1.1,h.2⟩
  exact (measure_mono hsub).trans (slab (D:=(readFlag A m).comp (P.lift t)) hm ht hd _
    (fun _ h ↦ h.1) hz)

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
