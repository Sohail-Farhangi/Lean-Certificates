module

public import PCoeff.GulfStray

/-! # The displacement is unique at a common threshold outside the stray visits -/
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
namespace Gulf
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


def strays (p : Rows (Fin k)) (E J : List (Arrow (Fin k))) (δ Q u : ℝ) :=
  ⋃ h : Site p, stray h E J δ Q u

theorem Encounter.unique (hk : 3 ≤ k) (hu : u ∈ Ioo (0:ℝ) 1)
    (hc : (widthMap H x,z) ∉ strays T.row T.L T.R δ Q u)
    (he : Encounter T H x z a u) (he' : Encounter T H x z b u) : a = b := by
  have hm (h : Site T.row) (D : Port T.row T.L T.R h.chart.val)
      (hd : (widthMap H x,z) ∈ D.event (h.zone u)) :
      (widthMap H x,z) ∈ h.modest D δ Q u := by
    by_contra hn
    exact hc (mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨D,hd,hn⟩⟩)
  obtain ⟨h,D,_,hd,rfl⟩ := he
  obtain ⟨g,P,_,hp,rfl⟩ := he'
  obtain ⟨hs,hg,_⟩ := h.agree g D P T.cut T.standard hk hu (hm h D hd) (hm g P hp)
  rw [hs,show h.after = g.after from congrArg Site.after hg]

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
