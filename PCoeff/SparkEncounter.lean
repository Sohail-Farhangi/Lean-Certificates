module

public import PCoeff.SparkLocal

/-! # Every ordinary encounter has the precision property -/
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

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Spark
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Riding.Ports
variable {ε : ℝ}


theorem encounter_bound {u₁ : ℝ} (hk : 4 ≤ k) (hr : Solitary T.row)
    (he : Entrance T (widthMap H x) z)
    (hu : 0 ≤ u) (hf : Encounter T H x z g u₁)
    (hs : (widthMap H x,z) ∉ strays T.row T.L T.R δ Q u₁)
    (hn : (widthMap H x,z) ∉ Cavity.cloud T.row T.L T.R ((1+2*cloudCost k 0)*u₁))
    (hδ : 0 < δ) (hk' : k*δ ≤ 1)
    (ht : 2*tariff' T*u ≤ speedAt u₁) :
    Precision T (widthMap H x) z u (g/2) (tariff' T*u*g) := by
  obtain ⟨h,P,rfl,ha,rfl⟩ := hf
  have hw := P.widths T.cut ha.1
  have hm : (widthMap P.block x,z) ∈ h.modest P δ Q u₁ := by
    by_contra hc
    exact hs (mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨P,ha,hc⟩⟩)
  exact local_bound hk hr he hu P.left hw h.layout h.active (h.available T.standard)
    (h.solitary hr) ha.2 (fun hh ↦ hn (mem_iUnion.mpr ⟨(h.chart,h.w,h.side),
      mem_iUnion.mpr ⟨P,ha.1,hh⟩⟩)) hm.1.2.2.1 hδ hk' hm.1.2.2.2.1.2.1 ht

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
