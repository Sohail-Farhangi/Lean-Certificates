module

public import PCoeff.BowerFree
public import PCoeff.BowerDivision

/-! # Two ordered rotations with disjoint visits and incommensurable jumps -/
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
namespace Bower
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


def SequenceAt (T : Shining π) (X z : Space k) (d a u : ℝ) (N : ℕ)
    (L₀ : List (Arrow (Fin k))) (D t b c : ℝ) (i j : Fin k) :=
  ∃ q r M l y Y, M++l <+: L₀ ∧
    Column T X z d a u N q M y i ∧ Column T X z d a u N r (M++l) Y j ∧
    Walk q l r ∧ Widths l y Y ∧ D < y i ∧ D < Y j ∧
    |q.jump y i| = Bank.tails D q y ∧ |r.jump Y j| = Bank.tails D r Y ∧
    height q (undo M z) i ≤ t ∧ height r (undo (M++l) z) j ≤ t ∧
    b < (y i-D)*height q (undo M z) i ∧
    c < (Y j-D)*height r (undo (M++l) z) j ∧
    Y i ≤ D ∧ i ∉ itinerary l j ∧ FreePair |q.jump y i| |r.jump Y j|

theorem sequence (he : Entrance T x z) (hs : Solitary T.row) (hn : i ≠ j)
    (h : Column T x z d a u N₀ q M y i)
    (h' : Column T x z d a u N₀ r N Y j)
    (h₀ : N <+: E) (hl : M.length ≤ N.length) (hd : D < y i) (hd' : D < Y j)
    (hg : |q.jump y i| = Bank.tails D q y) (hg' : |r.jump Y j| = Bank.tails D r Y)
    (ht : height q (undo M z) i ≤ t) (ht' : height r (undo N z) j ≤ t)
    (hb : b < (y i-D)*height q (undo M z) i)
    (hc : c < (Y j-D)*height r (undo N z) j) :
    SequenceAt T x z d a u N₀ E D t b c i j := by
  obtain ⟨l,rfl,hL⟩ := h.path.rest h'.path h.widths h'.widths hl
  have hw := Cape.later h.path h.widths hL h'.widths
  have hp := h.path.valid T.standard.1
  obtain ⟨o,ho⟩ := h.edge
  obtain ⟨w,hw'⟩ := h'.edge
  refine ⟨q,r,M,l,y,Y,h₀,h,h',hL,hw,hd,hd',hg,hg',ht,ht',hb,hc,
    Bank.Trove.spent hp ho hg hL hw hw' hn hd',Bank.Trove.avoid hp ho hg hL hw hn hd',?_⟩
  exact Bower.free hp (hs _ ⟨M,h.path⟩) (widths_independent h.path h.widths he.ind)
    (he.ahead h.path) ho hL hw (by rw [← undo_append h.path hL]; exact he.ahead h'.path j) hn

theorem order (he : Entrance T x z) (hs : Solitary T.row) (hn : i ≠ j)
    (hi : Sweep T x z d a u N₀ E D t b i) (hj : Sweep T x z d a u N₀ E D t c j) :
    SequenceAt T x z d a u N₀ E D t b c i j ∨
      SequenceAt T x z d a u N₀ E D t c b j i := by
  obtain ⟨q,M,y,hm,h,hd,hg,ht,hb⟩ := hi
  obtain ⟨r,N,Y,hn',h',hd',hg',ht',hc⟩ := hj
  rcases le_total M.length N.length with hl|hl
  · exact Or.inl (sequence he hs hn h h' hn' hl hd hd' hg hg' ht ht' hb hc)
  exact Or.inr (sequence he hs hn.symm h' h hm hl hd' hd hg' hg ht' ht hc hb)

end Bower

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
