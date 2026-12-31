module

public import PCoeff.ChestnutSurvives

/-! # Propagating a height bound backwards at adjustable scales -/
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
namespace Chestnut
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


open Rowan

theorem guard (hc : Survey T H x z f d R u)
    (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1) (h₀ : 16*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y) (hp : M <+: spell H)
    (ho : Chestnut.cost k b L*d ≤ y o) (ha : k*(32*u) < y o*height q (undo M z) o)
    (ha' : Chestnut.cost k b L*u ≤ y o*height q (undo M z) o)
    (ht₀ : 1 ≤ R*(t*d)) (hm : ∀ j, L*d ≤ y j → height q (undo M z) j ≤ t) :
    Bank.Trove.Guard (Chestnut.cost k b L*d) t T.row M (widthMap H x) z := by
  intro r N Y hn hN hY
  refine ⟨hc.entrance.ahead hN,?_⟩
  intro i hi
  by_contra! h₁
  have h₂ : Pier.lit (height r (undo N z)) i d R := ht₀.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁.le hc.pos.le) hc.large)
  obtain ⟨l,rfl,hL⟩ := hN.rest h hY hw hn.length_le
  obtain ⟨j,_,hj,h₃⟩ := Chestnut.survives hc hd ht hb hr h₀ hN hY hL (Cape.later hN hY hL hw)
    hp ho ha ha' h₂ hi.le
  exact h₁.not_ge (h₃.trans (hm j hj))

end Chestnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
