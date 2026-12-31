module

public import PCoeff.BirchActive

/-! # A selected sweep completed in a small fraction of the test time -/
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
namespace Birch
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

open Riding.Alto


def Swift (T : Shining π) (x z : Space k) (d a u : ℝ) (N : ℕ)
    (E : List (Arrow (Fin k))) (D t b τ : ℝ) (i : Fin k) :=
  ∃ q M y, M <+: E ∧ Column T x z d a u N q M y i ∧
    D < y i ∧ |q.jump y i| = Bank.tails D q y ∧
    height q (undo M z) i ≤ t ∧ b < (y i-D)*height q (undo M z) i ∧
    y i * height q (undo M z) i ≤ tariff N*u*τ*|q.jump y i|

theorem speed (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (hu : u ∈ Icc (0:ℝ) (1/20)) (ht : 0 < height T.row z ⬝ᵥ f)
    (hp : Pin H x z f δ) (hD : 0 ≤ D) (hD' : 2*(d/δ) ≤ D)
    (hb : cutoff T*u ≤ b) (hc : cutoff T*u ≤ c)
    (h : Bower.SequenceAt T (widthMap H x) z d a u N₀ E D t b c i j) :
    Swift T (widthMap H x) z d a u N₀ E D t b (height T.row z ⬝ᵥ f) i ∨
    Swift T (widthMap H x) z d a u N₀ E D t c (height T.row z ⬝ᵥ f) j := by
  obtain ⟨q,r,M,l,y,Y,hp',h₁,h₂,hl,hw,hx,hX,hg,hG,ht',hT,hb',hc',_,hi,_⟩ := h
  obtain ⟨ha,hn⟩ := active he hf hs hp hu.1 hD hD' h₁ (hb.trans_lt hb')
  obtain ⟨ha',hn'⟩ := active he hf hs hp hu.1 hD hD' h₂ (hc.trans_lt hc')
  rcases transit hr he hf hs hd hd' hk h₁ h₂ hl hw hi hu ht ha ha' hn hn' with h|h
  · have hm : M <+: M++l := ⟨l,rfl⟩
    exact .inl ⟨q,M,y,hm.trans hp',h₁,hx,hg,ht',hb',h⟩
  exact .inr ⟨r,M++l,Y,hp',h₂,hX,hG,hT,hc',h⟩

end Birch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
