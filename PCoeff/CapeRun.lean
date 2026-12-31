module

public import PCoeff.CapeLayout

/-! # An unsigned terminal tower carrying an appreciable part of the area -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}


structure Run (T : Shining π) (x z f : Space k) (D t d R L u : ℝ)
    (q : Rows (Fin k)) (M : List (Arrow (Fin k))) (y : Space k)
    (i : Fin k) (W : List (Fin k)) : Prop where
  path : Walk T.row M q
  widths : Widths M x y
  rows : ∃ σ A B, q = orient σ (A++[i]) (B++i::W)
  unsigned : ¬ Signed q (undo M f)
  big : D < y i
  area : Bank.cap k D t < (y i-D)*height q (undo M z) i
  low : R * (height q (undo M z) i*d) < 1
  span : spanLen W y ≤ k*D
  drift : D*t/2*d < L*spanLen W y
  order : Layout W y d t (wallRate T*u)

theorem run (hc : Cruise T H x z f d R R' a K u) (hb : 2*R*(wallRate T*u) < 1)
    (hn : (widthMap H x,z) ∉ rare T (floorAt R') (fare R') u)
    (hl : breadth k K * d ≤ D) (ht : 1 ≤ R*(t*d)) (hd : 0 < D) (ht' : 1 ≤ t)
    (hp : Pin H x z f δ) (hD : 2*(d/δ) ≤ D)
    (ha : Bank.costFactor k * D * t + k*(2*(wallRate T*u)) < (Speed.length T.L)⁻¹)
    (hu : k*(2*(wallRate T*u)) < Bank.cap k D t)
    (hu' : wallRate T*u ≤ D*t/2) (hu'' : wallRate T*u < t*d) (hd' : d ≤ D)
    (hL : (height T.row z ⬝ᵥ f)*d ≤ L) :
    ∃ q M y i W, Run T (widthMap H x) z f D t d R L u q M y i W := by
  obtain ⟨q,M,y,i,j,h,hw,hq,hi,hg,hi',ha'⟩ :=
    pinned hc hb hn hl ht hd ht' hp hD ha
  have he := hc.main
  have hs := he.check
  have hp' := h.valid T.standard.1
  have hh := unsigned hs hp hd.le hD h hw (hu.trans ha')
  have hy := (h.width_iff.mp hw).1
  obtain ⟨σ,A,B,W,heq⟩ := orient_ends hp' hq
  rw [Helm.gap hp' heq hy] at hg
  have ho := clipped he.size he.solitary hs he.rate he.win.2 hd h hw heq hg hi' ha'
  have hW := (Deck.laps hp' heq 0).1
  refine ⟨q,M,y,i,W,h,hw,⟨σ,A,B,heq⟩,hh,hi,ha',?_,hg,
    lower_span hs.entrance h hw hh he.time heq rfl hs.shift hs.pos hd' hg hi' ha'
      (hs.payment.trans hu') hL,distribution hW hy hs.pos (zero_lt_one.trans_le ht') hu'' ho⟩
  exact lt_of_not_ge fun ha₀ ↦ hn (hc.broad hb h hw ha₀ (hl.trans hi.le))

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
