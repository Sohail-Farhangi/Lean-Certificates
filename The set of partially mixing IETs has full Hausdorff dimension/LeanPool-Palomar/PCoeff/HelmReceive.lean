module

public import PCoeff.GateFirst
public import PCoeff.StrandVisit
public import PCoeff.HelmRare

/-! # Recording an irregular gate at the original entrance -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}


open Bay.Helm

theorem receive_dim {H : Block p E J 1} (K : Return.Cut p E J) (hx : x ∈ slice J)
    (hl : Walk p l q) (hv : l <+: spell H) (hv' : l ≠ spell H)
    (he : ∃ g : Site p, g.chart.val = q ∧ (undo l (widthMap H x),undo l z) ∈ dimmer g δ u) :
    (widthMap H x,z) ∈ dimVisits p E J δ u := by
  obtain ⟨g,rfl,hh⟩ := he
  obtain ⟨D,hD,hg⟩ := port K hl hv hv'
  refine mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨D,(D.tile_eq (width_apply K H hx).1).mpr ?_,?_⟩⟩
  · rw [hg]
    exact (width_apply K H hx).2
  rw [Dock.shift,hD]
  exact hh

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
