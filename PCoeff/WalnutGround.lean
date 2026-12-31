module

public import PCoeff.WalnutAbove
public import PCoeff.WalnutFlag
public import PCoeff.WalnutMany
public import PCoeff.WalnutShort
public import PCoeff.WalnutCompetitor

/-! # The information required at the trimmed terminal chart -/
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
namespace Walnut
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

open Pine
variable {p₁ : Rows (Fin k)} {v₁ : Space k} {H₀ : ℝ}


open Juniper

open Acorn Hazel Maple
variable {P₀ : ℝ} {A₃ E₃ H₃ S₃ : ℝ}

structure Ground (T : Shining π) (H : Block T.row T.L T.R 1)
    (x z f : Space k) (d R u b : ℝ) (N : ℕ) (D t : ℝ)
    (r : Rows (Fin k)) (J : List (Arrow (Fin k))) (Y : Space k) (j : Fin k) (σ : Side) : Prop where
  survey : Survey T H x z f d R u
  small : d ≤ T.eps
  uniform : Riding.Ria.uniform (product ℝ T.R) b
  path : Walk T.row J r
  widths : Widths J (widthMap H x) Y
  inside : J <+: spell H
  clean : Clean J j
  spin : points σ (r.jump Y j)
  space : d + |r.jump Y j| ≤ Y j
  high : height r (undo J z) j = t
  tall : 1 ≤ t
  pos : 0 < D
  narrow : D ≤ d
  tiny : k*D ≤ d/2
  form : t*D = 4*(wallRate T*u)
  broad : barrier k b N*d < Y j
  coarse : Bank.Trove.Guard (barrier k b N*d) t T.row J (widthMap H x) z
  ample : due k b N*d ≤ Y j
  rich : due k b N*u ≤ Y j*height r (undo J z) j
  wide : toll₀ k b*d ≤ Y j
  price : toll₀ k b*u ≤ Y j*height r (undo J z) j

namespace Ground
variable (Z : Ground T H x z f d R u b N₀ D t r J Y j σ)
include Z

theorem pay : wallRate T*u < t*D := by
  have hh : 0 < t*D := mul_pos (zero_lt_one.trans_le Z.tall) Z.pos
  linarith only [hh,Z.form]

end Ground

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
