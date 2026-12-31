module

public import PCoeff.BoomLaunch

/-! # Returning a chosen label to a terminal position -/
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


theorem toll (h : Walk T.row M q) (hi : 1 ≤ R * (height q (undo M z) i*d))
    (hl : K*d ≤ y i) :
    missed T.row (widthMap H x) f < height q (undo M z) i * (y i-d) :=
  (hc.ample h hi hl).trans_le (mul_le_mul_of_nonneg_left
    (by linarith only [hc.check.pos]) (hc.check.entrance.ahead h i).le)

theorem reach (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : K*d ≤ y i) :
    ∃ r N Y j, Walk T.row N r ∧ Widths N (widthMap H x) Y ∧ Ends r i j ∧
      height q (undo M z) i = height r (undo N z) i ∧ y i = Y i ∧ ∀ m, Y m ≤ y m := by
  have he := hc.check.entrance
  have hz := source_base T.cut T.standard he.tall
  have ht := Flint.time h T.standard.1 hw (slice_normal T.cut he.wide)
    (fun m ↦ (height_le hz.1 m).trans_eq hz.2) (he.ahead h) hc.check.shift.ge
    (hc.toll h hi hl)
  obtain ⟨N,h₁,h₂,h₃⟩ := Helm.extend hc.exit he.tall hc.win.1 h hw ht
  have hn : pole M i ≠ pole (M++N) i := by
    intro heq
    rw [← Strand.vertical h T.standard.1,heq,h₃,
      Strand.vertical (T.cut.loop H) T.standard.1] at ht
    exact (hc.win.1 z he.tall i).not_ge ht
  obtain ⟨r,L,Y,j,_,h',hw',ha,hb,hc',hd⟩ := approach h hw h₁ h₂ hn
  exact ⟨r,L,Y,j,h',hw',ha,by rw [← Strand.vertical h T.standard.1,hb,
    Strand.vertical h' T.standard.1],hc',hd⟩

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
