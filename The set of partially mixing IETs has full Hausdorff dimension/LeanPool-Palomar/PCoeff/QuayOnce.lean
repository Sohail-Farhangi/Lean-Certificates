module

public import PCoeff.BayPost
public import PCoeff.DeckRun

/-! # A single win in the orientation of the chosen terminal -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


theorem once (hwf : Wharf p i j A B C D₁) (hx : ∀ m, 0 < x m) (hh : d + x j ≤ x i)
    (hd : 0 < d) :
    ∃ r y, Step p ⟨.top,i,j⟩ r ∧ Widths [⟨.top,i,j⟩] x y ∧
      d ≤ y i ∧ ∀ m, m ≠ i → y m = x m := by
  have hs : p = orient .top ((A++j::B)++[i]) (C++i::(D₁++[j])) := by
    have hb := hwf.bot
    have ht := hwf.top
    cases p with | mk U V =>
    change U = _ at ht
    change V = _ at hb
    subst U V; simp [orient]
  obtain ⟨hi,r,h⟩ := Deck.sweep hwf.valid hs
  obtain ⟨y,hw,_⟩ := Deck.sweep_fit h hx hi (by simp [spanLen]; linarith)
  change Walk p [⟨.top,i,j⟩] r at h
  change Widths [⟨.top,i,j⟩] x y at hw
  have hv := (h.width_iff.mp hw).2
  rw [product,List.map_singleton,List.prod_singleton] at hv
  have he (m) (hm : m ≠ i) : y m = x m := by
    rw [hv,Arrow.mul_other _ _ hm]
  have hj := he j hwf.different.symm
  have hw' := congrFun hv i
  change x i = ((⟨.top,i,j⟩ : Arrow (Fin k)).matrix ℝ *ᵥ y) (⟨.top,i,j⟩ : Arrow (Fin k)).winner at hw'
  rw [Arrow.mul_winner] at hw'
  change x i = y i + y j at hw'
  refine ⟨r,y,?_,hw,by linarith,he⟩
  cases h with | cons he h =>
    cases h
    exact he

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
