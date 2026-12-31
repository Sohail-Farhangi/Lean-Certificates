module

public import PCoeff.BendData
public import PCoeff.BendWord

/-! # Charge a band in the reflected chart -/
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
namespace Bend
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

theorem bridge (hk₀ : 4 ≤ k) (ht₀ : Peak.Symmetric T) (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (h₁ : Column T (widthMap H x) z d a u N₀ q M y i)
    (h₂ : Column T (widthMap H x) z d a u N₀ r (M++l) Y j)
    (h : Walk q l r) (hw : Widths l y Y) (hi : i ∉ itinerary l j)
    (hF : Band (Shape.turn q) y i (Shape.turn r) Y j F) :
    volume.real F ≤ Riding.Glen.levy (height T.row z ⬝ᵥ widthMap H x) N₀ u (q.jump y i)
      (y i*height q (undo M z) i) +
      Riding.Glen.levy (height T.row z ⬝ᵥ widthMap H x) N₀ u (r.jump Y j)
        (Y j*height r (undo (M++l) z) j) := by
  obtain ⟨g,m,hR⟩ := sym_room hk₀ ht₀ hr he.wide he.tall true
  change Marks (Shape.turn T.row) at m
  change Room m (widthMap H x) (-z) T.eps g at hR
  have hA := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  have ht : Terminal (Shape.turn q).top i ∨ Terminal (Shape.turn q).bottom i := by
    obtain ⟨o,σ,A,B,heq⟩ := h₁.edge
    rw [heq]
    cases σ
    · exact Or.inr ⟨A,rfl⟩
    · exact Or.inl ⟨A,rfl⟩
  have hn : (N₀+1:ℝ) ≤ need N₀ := by
    unfold need; linarith only [Nat.cast_nonneg (α:=ℝ) N₀,sq_nonneg (N₀:ℝ)]
  have hn' := mul_le_mul_of_nonneg_right hn hd.le
  have h₀ : |(Shape.turn T.row).jump (widthMap H x) ⬝ᵥ f| = d := by
    rw [jump,neg_dotProduct,abs_neg,hs]
  have hx := (slice_normal T.cut he.wide).1
  have hg (p : Rows (Fin k)) (y : Space k) (i) : |(Shape.turn p).jump y i| = |p.jump y i| := by
    rw [jump,Pi.neg_apply,abs_neg]
  have hc := Riding.Glen.initial (l:=i) (i:=j) (f:=f) hR (by rw [Mirror.vertical]; exact hA)
    (by rw [h₀]; exact hd') (paid T.standard.1 hx hf.2)
    (Mirror.walk h₁.path) (Mirror.widths h₁.path h₁.widths)
    (Mirror.solitary hr _ ⟨_,Mirror.walk h₁.path⟩) (widths_independent h₁.path h₁.widths he.ind) ht hk
    (by rw [h₀]; exact hd) (by rw [hg]; exact h₁.open_gap) (by rw [hg,h₀]; exact h₁.gap)
    (by rw [hg]; linarith only [h₁.broad,h₁.gap,h₁.open_gap,hd,hn'])
    (by rw [h₀]; linarith only [h₁.broad,h₁.gap,h₁.open_gap,hd,hn'])
    (Mirror.walk h) (Mirror.widths h hw) (by rwa [word,List.mem_reverse])
    (by rw [hg]; exact h₂.open_gap)
    (by rw [hg]; linarith only [h₂.broad,h₂.gap,h₂.open_gap,hd,hn'])
    (by rw [h₀]; linarith only [h₂.broad,h₂.gap,h₂.open_gap,hd,hn']) hF
  rwa [Mirror.vertical,high,← List.map_append,high,toll,toll] at hc

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
