module

public import PCoeff.WalnutCover
public import PCoeff.WalnutExclude

/-! # No confined pivot survives the wall at its own level -/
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


theorem no_pivot (P₀ : Pivot T H x z f d (Q*u)⁻¹ u (scales T δ a b) q M y i)
    (ha : 0 < a) (hu : 0 < u) (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : (Q*u)⁻¹*(Riding.Fennel.rate b*u) < 1)
    (h₀ : 16*(Q*u)⁻¹*(wallRate T*u) < 1) (h₁ : 8*k*(Q*u)⁻¹*(wallRate T*u) < 1)
    (hz : z ∈ inlet T.row T.L) (hp : Pin H x z f δ)
    (ht' : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hh : covered T δ a b u (widthMap H x) z)
    (hF : confined T Q (scales T δ a b) u (widthMap H x) z) : False := by
  let n := level q y (height q (undo M z)) i d (Q*u)⁻¹
  let w := scales T δ a b
  let N := turns T δ (Elm.prior w n)
  have hc := P₀.survey
  have hn : |q.jump y i| ≤ N*d := (hF rfl hz P₀).trans
    (mul_le_mul_of_nonneg_right (turn_bounds T δ (Elm.prior w n)).1 hc.pos.le)
  obtain ⟨hM,⟨j,hj,hij,_⟩,hs⟩ := P₀.opening
  have hg := (P₀.pos j).trans_le (gap_le P₀.valid P₀.pos hj hij)
  have hw : stake k a b N*d ≤ y i := (mul_le_mul_of_nonneg_right
    (Rowan.rule (plan T δ a b) n) hc.pos.le).trans P₀.active.2
  exact Walnut.exclude hc ha hu hd ht hb hr h₀ h₁ P₀.path P₀.widths hM hj hg hn
    P₀.active.1 hw (by linarith only [hs,hc.pos]) hz hp ht'
    (hh n (Pier.ceiling ..)) (le_max_left ..) (le_max_right ..) (paid T b N)
    (zero_le_one.trans (le_max_left ..))

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
