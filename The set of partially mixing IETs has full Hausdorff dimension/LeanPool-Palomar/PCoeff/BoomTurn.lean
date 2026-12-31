module

public import PCoeff.BoomReach
public import PCoeff.BoomMarch
public import PCoeff.BoomTiny

/-! # The local alternative for a column at a terminal position -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

namespace Launch
variable (hc : Launch T H x z f d R a K u)
include hc


theorem trial (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : K*d ≤ y i)
    (hm : ∀ m, y m ≤ R*d) (he : Ends q i j) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u ∨
      Progress T (widthMap H x) z y (height q (undo M z) i) (y i-3*d) := by
  rcases lt_or_ge |q.jump y i| (2*d) with hg|hg
  · exact .inl (hc.tiny h hw hi hl hg)
  have hn := Boom.unsigned hc.check h hw (hc.toll h hi hl) hg
  have hx := hc.check.entrance
  have hp := hc.check.pos
  have hR := zero_le_one.trans hc.check.large
  have hb := measureReal_nonneg.trans hc.check.payment
  have hh : WindowCost q y (undo M z) d (height T.row z ⬝ᵥ f) R (wallRate T*u) :=
    ⟨hc.time,hc.cap,fun m ↦ (Cliff.early hx hc.time h hw hn m).trans hc.check.payment,
      fun m ↦ (mul_nonpos_of_nonneg_of_nonpos (hx.ahead h m).le
        (sub_nonpos.mpr (hm m))).trans (mul_nonneg hR hb)⟩
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends (h.valid T.standard.1) he
  have h₀ : 4*d ≤ y i := by
    linarith only [hl,hp,mul_le_mul_of_nonneg_right hc.wide hp.le]
  rcases hc.check.choice hc.size hc.solitary hc.rate hc.win.2 h hw hn hh hq hi
    (hc.pay hi) h₀ with ht|⟨C,j',V,rfl,_,hne,_,hV,_,hj,_⟩
  · rw [Helm.gap (h.valid T.standard.1) hq (h.width_iff.mp hw).1] at hg
    exact (ht.2.1.not_ge hg).elim
  exact .inr (march hx h hw hq hne hp h₀ hV hj)

theorem turn (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : K*d ≤ y i)
    (hm : ∀ m, y m ≤ R*d) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u ∨
      Progress T (widthMap H x) z y (height q (undo M z) i) (y i-3*d) := by
  obtain ⟨r,N,Y,j,h',hw',he,hh,hy,hY⟩ := hc.reach h hw hi hl
  rw [hh] at hi ⊢
  rw [hy] at hl ⊢
  refine (hc.trial h' hw' hi hl (fun m ↦ (hY m).trans (hm m)) he).imp_right ?_
  rintro ⟨q',L,Y',i',h₁,h₂,h₃,h₄,h₅⟩
  exact ⟨q',L,Y',i',h₁,h₂,fun m ↦ (h₃ m).trans (hY m),
    h₄.trans (Finset.sum_le_sum fun m _ ↦ hY m),h₅⟩

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
