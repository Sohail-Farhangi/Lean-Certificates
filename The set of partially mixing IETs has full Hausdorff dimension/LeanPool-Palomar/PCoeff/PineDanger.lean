module

public import PCoeff.PineContest
public import PCoeff.PineWalls

/-! # The compulsory competitor for the short-gap alternative -/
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
namespace Pine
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

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}


def danger (T : Shining π) (q : Rows (Fin k)) (y v : Space k)
    (i : Fin k) (d B D u : ℝ) :=
  ∀ {σ A B' W}, q = orient σ (A++[i]) (B'++i::W) →
    ∃ j, j ≠ i ∧ D*u < y j*height q v j ∧ y j < B*d ∧
      (j ∈ W → Riding.Spray.radius 16 (y i) (height q v i) (q.jump y i)
        < 4*height q v j) ∧
      (j ∉ W → y j < d ∧ height q v i*y j ≤ 2*(wallRate T*u))

theorem narrow (P₀ : Pivot T H x z f d R u (Rowan.steps (bar T δ a b L)) q M y i)
    (ha : 0 < a) (hd : d ≤ T.eps) (hz : z ∈ inlet T.row T.L) (hp : Pin H x z f δ)
    (ht : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hh : walls T δ a b L R' u (widthMap H x) z)
    (hD : capW T δ a b L*(2*wallRate T) ≤ D)
    (hR : k*(2*D) ≤ (Speed.length T.L)⁻¹*R') (hR' : 0 ≤ R')
    (hg : |q.jump y i| ≤ (4*Elm.prior (Rowan.steps (bar T δ a b L))
      (level q y (height q (undo M z)) i d R)+1)*d) :
    L*d ≤ y i ∧ danger T q y (undo M z) i d (capW T δ a b L) D u := by
  let n := level q y (height q (undo M z)) i d R
  have h₀ := Pier.ceiling q y (height q (undo M z)) i d R
  obtain ⟨h,hL,hy,hv⟩ := column P₀ ha hg
  obtain ⟨_,_,_,h₁,h₂⟩ := bar_bounds T δ a b L n
  have h₃ := P₀.ladder.mono h₀
  have h₄ : |q.jump y i| + d ≤ y i := by linarith only [P₀.opening.2.2,P₀.survey.pos]
  refine ⟨hL,?_⟩
  intro σ A B W hq
  exact contest P₀.survey hd hz hp ht hb (hh n h₀) P₀.opening.1 h P₀.active.1 h₄ hy hv
    (h₁.trans h₃) (h₂.trans h₃) (large ..) hD hR hR' hq

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
