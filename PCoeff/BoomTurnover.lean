module

public import PCoeff.BoomForward

/-! # The terminal rank drops when a new broad opponent takes over -/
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


theorem no_rival (hq : q = orient σ (A++[i]) (B++i::((C++[j])++V)))
    (ht : ∀ m ∈ V, y m < d) (hl : y m < y i) (he : Ends q i m) (hn : i ≠ m)
    (hb : y i - spanLen V y < y j) : ¬ rival q i d y := by
  cases V using List.reverseRecOn with
  | nil =>
    have hj : Ends q i j :=
      ⟨σ,A,B++i::C,by simpa [List.append_assoc] using hq⟩
    rcases he.eq_or_swap hj with ⟨_,h⟩|⟨_,h⟩
    · rw [show spanLen [] y = 0 by simp [spanLen],sub_zero,← h] at hb
      exact (lt_asymm hl hb).elim
    exact (hn h.symm).elim
  | append_singleton W j' =>
    exact reserve (q:=q) (i:=i) (j:=j') ⟨σ,A,B++i::((C++[j])++W),by
      simpa [List.append_assoc] using hq⟩ (ht _ (by simp))

theorem turnover (hs : Walk q l r) (ht : Widths l y Y) (hh : Step r e p) (hw : WidthStep e Y v)
    (hi : ¬ rival q i d y) (he : d ≤ y e.winner) :
    fuel p e.loser d v < fuel q i d y := by
  have hv : Widths (l++[e]) y v := by
    exact widen hs ht (.cons hh (.nil _)) ⟨v,hw,(hh.width_iff.mp hw).1,rfl⟩
  rcases lt_or_ge (v e.winner) d with hl|hl
  · exact spent hv he hl
  obtain ⟨w,_,hw'⟩ := hh.carries
  exact restore hv hi ⟨_,w,hh.1,hw',hl⟩

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
