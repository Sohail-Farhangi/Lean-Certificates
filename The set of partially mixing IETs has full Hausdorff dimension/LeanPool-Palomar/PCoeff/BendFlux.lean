module

public import PCoeff.FordBound
public import PCoeff.BendFork

/-! # Total directed flux into the second selected column -/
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


theorem flux (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (h₁ : Column T (widthMap H x) z d a u N₀ q M y i)
    (h₂ : Column T (widthMap H x) z d a u N₀ r (M++l) Y j)
    (h : Walk q l r) (hw : Widths l y Y) (hi : i ∉ itinerary l j) :
    volume.real (Riding.Ford.Passage l i j r Y) ≤ Riding.Glen.levy (height T.row z ⬝ᵥ widthMap H x) N₀ u (q.jump y i)
      (y i*height q (undo M z) i) +
      Riding.Glen.levy (height T.row z ⬝ᵥ widthMap H x) N₀ u (r.jump Y j)
        (Y j*height r (undo (M++l) z) j) := by
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have hA := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  have ht : Terminal q.top i ∨ Terminal q.bottom i := by
    obtain ⟨o,σ,A,B,heq⟩ := h₁.edge
    rw [heq]
    cases σ
    · exact Or.inl ⟨A,rfl⟩
    · exact Or.inr ⟨A,rfl⟩
  have hn : (N₀+1:ℝ) ≤ need N₀ := by
    unfold need; linarith only [Nat.cast_nonneg (α:=ℝ) N₀,sq_nonneg (N₀:ℝ)]
  have hn' := mul_le_mul_of_nonneg_right hn hd.le
  subst d
  refine (Riding.Ford.bound h (h₁.path.valid T.standard.1) hw i j).trans ?_
  refine Riding.Ford.initial hR hA hd' hf.2 h₁.path h₁.widths
    (hr _ ⟨M,h₁.path⟩) (widths_independent h₁.path h₁.widths he.ind) ht hk hd
    h₁.open_gap h₁.gap ?_ ?_ h hw hi h₂.open_gap ?_ ?_ measurableSet_Ico
  · linarith only [h₁.broad,h₁.gap,h₁.open_gap,hd,hn']
  · linarith only [h₁.broad,h₁.gap,h₁.open_gap,hd,hn']
  · linarith only [h₂.broad,h₂.gap,h₂.open_gap,hd,hn']
  linarith only [h₂.broad,h₂.gap,h₂.open_gap,hd,hn']

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
