module

public import PCoeff.TorchShallow
public import PCoeff.CairnRival

/-! # Every sufficiently wide or large-gap column has an independent rival -/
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
namespace Torch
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

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}


open Cairn

theorem Shallow.rival (hh : Shallow T a δ L R u J₀ N₀ (widthMap H x) z)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hc : Column T (widthMap H x) z d a u N₀ q M y i)
    (hp' : Pin H x z f δ) (ht' : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hl : reach T (Cairn.fee R J₀ N₀*u)*d ≤ y i ∨ d ≤ L*|q.jump y i|)
    (he : Entrance T (widthMap H x) z)
    (hb : 0 ≤ b) (h₁ : k*b ≤ (height T.row z ⬝ᵥ widthMap H x)*(R*u))
    (hJ : 16 ≤ J₀) (hq : q = orient σ (A++[i]) (B++i::W)) :
    ∃ j, j ≠ i ∧ b/2 < y j * height q (undo M z) j ∧
      (j ∈ W → Riding.Spray.radius J₀ (y i) (height q (undo M z) i) (q.jump y i)
        < 4*height q (undo M z) j) := by
  have hp := hc.path.valid T.standard.1
  have hy := (hc.path.width_iff.mp hc.widths).1
  have ht := sweep_radius hJ hd hc.open_gap (he.ahead hc.path i) hc.gap hc.broad
  apply obstacle hp hq hy (he.ahead hc.path) (by rw [← Helm.gap hp hq hy]; exact ht.1)
    ht.2 hb
  rintro ⟨M',q',Y',h',hw',hr⟩
  have hh' := hh rfl hx hz hf hp' hs ht' hc ⟨M',q',Y',h',hw',hr.trans h₁⟩
  exact hl.elim hh'.1.not_ge hh'.2.not_ge

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
