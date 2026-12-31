module

public import PCoeff.RowanBefore
public import PCoeff.YewDuo

/-! # An avoided active descendant has only a short gap -/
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
namespace Rowan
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


theorem short (P₀ : Tip T H x z f d R u wn q M y i)
    (h : Walk q l r) (hw : Widths l y Y)
    (he : Beyond r Y (undo (M++l) z) o l i d R 16)
    (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1) (h₀ : 16*R*(wallRate T*u) < 1)
    (ho : 16*d ≤ Y o) (ha : k*(32*u) < Y o*height r (undo (M++l) z) o) :
    |q.jump y i| ≤ (4*prior wn (level q y (height q (undo M z)) i d R)+1)*d := by
  have hc := P₀.survey
  have hp := hc.pos
  have hv := mul_le_mul_of_nonneg_right
    (P₀.ladder.floor (level q y (height q (undo M z)) i d R)) hp.le
  by_contra! hg
  have h₂ : 2*d ≤ |q.jump y i| := by linarith only [hg,hp,hv]
  obtain ⟨m,hm,_,_⟩ := P₀.opening.2.1
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends P₀.valid hm
  rw [Helm.gap P₀.valid hq P₀.pos] at h₂
  obtain ⟨C,j,rfl,hn,hj⟩ := P₀.terminal hq h₂
  have hh : Ends q i j := ⟨σ,A,B++i::C,by simpa [List.append_assoc] using hq⟩
  have h₃ := surcharge hc h₀ P₀.path P₀.widths P₀.active.1 hh hn hj P₀.opening.2.2
  obtain ⟨N,X,hN,hX,hit,hs,hD,_⟩ := P₀.duo h₀ hh hn
    (by linarith only [hg,h₃,hp])
  have hx : 16*d ≤ X j := by rw [hs _ hn.symm]; linarith only [hg,hv,h₃,hp]
  obtain ⟨J,rfl,hJ,hY⟩ := through hc P₀.path h hw he P₀.active.1 hN hX hit hx
  rw [← List.append_assoc] at ha
  have h₄ := Fir.meet hD hc hd ht hb hr (P₀.path.append hN)
    (widen P₀.path P₀.widths hN hX) hJ hY ho ha
  exact he.1 (h₄.elim (Bend.spread (Bend.self N i)) (Bend.spread hit))

end Rowan

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
