module

public import PCoeff.BowerSweep
public import PCoeff.BowerArea

/-! # A reserve of missing area from the independent rival -/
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
namespace Bower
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

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}


theorem ceiling (hh : Bell.Wall T a δ R u J₀ N₀ (widthMap H x) z)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hp : Pin H x z f δ) (ht : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hJ : 16 ≤ J₀) (hb : Bounds T d u a D t b N₀)
    (hc : b ≤ c) (h₀ : 0 ≤ ε)
    (h₁ : k*(2*ε) ≤ (height T.row z ⬝ᵥ widthMap H x)*(R*u))
    (h₂ : height T.row z ⬝ᵥ widthMap H x - ε ≤ c) :
    ¬ RegionAt T.row l (widthMap H x) z D t i c := by
  intro h
  obtain ⟨q,M,y,_,hc',_,_,_,ha⟩ := hb.materialize he hc h
  obtain ⟨o,ho⟩ := hc'.edge
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends (hc'.path.valid T.standard.1) ho
  obtain ⟨j,hj,hj',_⟩ := hh.rival hx hz hf hs hb.pos hc' hp ht he
    (mul_nonneg zero_le_two h₀) h₁ hJ hq
  have h₃ := pair_area he hc'.path hc'.widths hj
  linarith only [ha,hj',h₂,h₃,mul_pos (hb.pos.trans_le hb.width) (he.ahead hc'.path i)]

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
