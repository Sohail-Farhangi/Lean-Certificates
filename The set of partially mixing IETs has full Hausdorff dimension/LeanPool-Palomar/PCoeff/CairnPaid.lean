module

public import PCoeff.CairnGuard

/-! # Every sufficiently light qualifying column leaves distant levels at all later cuts -/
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
namespace Cairn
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

theorem Column.paid (hc : Column T (widthMap H x) z d a u N₀ q M y i)
    (hg : Gauge T a K) (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hu : 0 ≤ u) (hd : 0 < d) (hm : (N₀+1)*d ≤ T.eps)
    (hJ : 12 ≤ J₀) (hn : k*J₀ < N₀) (R : ℝ)
    (hT : Sparse T (widthMap H x) z q M y i J₀ (R*u))
    (hG : Guard T (widthMap H x) z a D (fee R J₀ N₀*u)) (hD : 0 ≤ D) :
    Encounter T H x z |q.jump y i| (fee R J₀ N₀*u) ∧
    D*((fee R J₀ N₀*u)*(height T.row z ⬝ᵥ widthMap H x)) <
      |q.jump y i| *height q (undo M z) i := by
  have hw := hc.win hg.solitary he hf hs hu hd hm hJ hn R hT
  have hh := pole_jump hc.path T.standard.1 hc.widths i
  have hv := vertical hc.path T.standard.1 z i
  have hp := hG.period hg hx he hw (Helm.solid hc.path T.standard.1 hc.open_gap)
    (Helm.pole_grid M i) (by rw [hv]; exact he.ahead hc.path i) hD (by rw [hh,hv]; exact hc.small)
  rwa [hh,hv] at hp

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
