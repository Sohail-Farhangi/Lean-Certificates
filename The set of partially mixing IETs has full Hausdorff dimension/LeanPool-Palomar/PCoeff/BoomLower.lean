module

public import PCoeff.BoomContest

/-! # A nonempty path to a position of strictly smaller rank -/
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


def Lower (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d : ℝ) : Prop :=
  ∃ r l Y j, Walk q l r ∧ Widths l y Y ∧ l ≠ [] ∧ fuel r j d Y < fuel q i d y ∧
    y i - 3*d ≤ Y j ∧ height q v i ≤ height r (undo l v) j

theorem lower (hc : Entrance T x z) (h : Walk T.row M q) (hw : Widths M x y)
    (hq : q = orient σ (A++[i]) (B++i::((C++[j])++V))) (hne : i ≠ j)
    (he : Ends q i m) (hm : i ≠ m) (hm' : y m < y i) (hb : d ≤ y j)
    (ht' : ∀ n ∈ V, y n < d)
    (hp : 0 < d) (hl : 4*d ≤ y i) (hV : spanLen V y < 2*d)
    (hj : y i < y j + spanLen V y + d) :
    Lower q y (undo M z) i d := by
  obtain ⟨h₀,Y,h',hw',hi',hY⟩ := steer (h.valid T.standard.1) (h.width_iff.mp hw).1 hq
    (by linarith only [hl,hp,hV])
  have hc' := h.append h'
  have ht := widen h hw h' hw'
  have hv := undo_cone hc' T.standard.1 (source_base T.cut T.standard hc.tall).1
  have hh : Ends (orient σ (A++[i]) (B++i::(V++(C++[j])))) i j :=
    ⟨σ,A,B++i::(V++C),by simp [List.append_assoc]⟩
  obtain ⟨e,r,Y',h₁,hw₁,hl₁,hu₁,hh₁⟩ := contest h' hw' (hc'.valid T.standard.1)
    hv (widths_independent hc' ht hc.ind) hh hne (by linarith only [hp,hl]) hb
    (by rw [hi']; linarith only [hp,hV] : y i-3*d ≤ Y i)
    (by rw [hY _ hne.symm]; linarith only [hp,hV,hj])
    (by rw [hi',hY _ hne.symm]; linarith only [hj])
    (by rw [hi',hY _ hne.symm]; exact no_rival hq ht' hm' he hm)
  refine ⟨r,_,Y',e.loser,h'.append h₁,widen h' hw' h₁ hw₁,by simp,hu₁,hl₁,?_⟩
  rw [undo_append h' h₁]
  rw [← stable T.standard.1 h h₀ h₀ h' z,undo_append h h']
  rwa [undo_append h h'] at hh₁

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
