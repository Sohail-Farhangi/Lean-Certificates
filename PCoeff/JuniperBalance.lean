module

public import PCoeff.JuniperDouble

/-! # One more complete lap balances the heights -/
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
namespace Juniper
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



theorem balance (P₀ : Duo q y v i j d R)
    (hp : q.Valid) (hy : ∀ m, 0 < y m) (hv : ∀ m, 0 < height q v m) (hd : 0 < d)
    (hg : |q.jump y j| - y i < d/16) (hl : 4*L*d ≤ y j) :
    ∃ l Y, Walk q l q ∧ Widths l y Y ∧ (∀ m, m ≠ j → Y m = y m) ∧
      Double q Y (undo l v) j i d (height q v j) ∧ 2*d ≤ Y j ∧ 2*d ≤ Y i ∧
      (L*d ≤ Y j ∨ L*d ≤ Y i) := by
  obtain ⟨σ,A,B,W,hq,hi⟩ := Elm.facing hp P₀.ends P₀.ne
  have h₀ := Helm.gap hp hq hy
  obtain ⟨hn,hj,J,hJ⟩ := Deck.laps hp hq 1
  obtain ⟨hw,he,hs⟩ := Deck.sizes hJ hj hy
    (by rw [Nat.cast_one,one_mul,← h₀]; linarith only [hd,P₀.fits])
  rw [Nat.cast_one,one_mul,← h₀] at he
  have hr := Deck.lap_rise (z:=v) hp hJ hn hi
  rw [Nat.cast_one,one_mul] at hr
  have hm := Cairn.untouched (z:=v) hp hJ hj
  have h₁ := hs i hi
  have h₂ : 2*d ≤ undo J y j := by linarith only [he,P₀.fits,hd]
  have h₃ : 2*d ≤ undo J y i := by linarith only [h₁,P₀.broad,hd]
  refine ⟨J,undo J y,hJ.1,hw,?_,?_,h₂,h₃,?_⟩
  · intro m hne
    rw [hJ.inv hj]
    simp [Order.atom,hne]
  · exact ⟨P₀.ends,P₀.ne,by linarith only [hd,h₂],by linarith only [hd,h₃],
      hm.ge,by linarith only [hr,hv i],by linarith only [hm,hv j],
      by linarith only [hr,P₀.higher]⟩
  by_contra! hh
  linarith only [hh.1,hh.2,h₁,he,hg,hl,P₀.broad,hd]

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
