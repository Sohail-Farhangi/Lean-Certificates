module

public import PCoeff.BellNear
public import PCoeff.TorchWide

/-! # Separate displacement and error estimates eliminate a broad encounter -/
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
namespace Bell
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


theorem wide (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (he : Entrance T (widthMap H x) z) (hx : x ∈ slice T.R)
    (hf : Wins H u x z f) (hp : Pin H x z f δ) (hδ : 0 < δ)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : End (face β q) i B C) (hn : C ≠ [])
    (ha : (y,direct β (undo M z)) ∈ Axis.key (face β q) i C u₁)
    (hd : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (h₀ : 0 ≤ height T.row z ⬝ᵥ f)
    (hg : g = spanLen C y) (h₁ : g ≤ d)
    (h₂ : 8*d ≤ y i) (h₃ : 4*d ≤ δ*y i)
    (hs : 8*((k:ℝ)+1)*missed T.row (widthMap H x) f < height q (undo M z) i * y i)
    (ha₀ : 0 ≤ u) (ha₁ : 0 ≤ u₁) (hm : d ≤ T.eps)
    (hu : u+(d/g+1)*u₁ ≤ u₂) (hb : u₂ < 1) (hc : wallRate T*u₂ < minimum T)
    (he₀ : ∀ n : ℕ, |d-n*g| ≤ g/2 → |d-n*g| ≤ b)
    (hS : ¬ Near (T:=T) H x z u₂ b) : False := by
  have hh := Torch.delay he hp hδ h hw hl hn hd h₀ hg h₁ h₂ h₃ hs
  subst g
  obtain ⟨hz,hg,hw',_,hv⟩ := ha
  have hj : Above T.row (widthMap H x) z (pole M i) (1-u₁) := by
    apply (he.above_iff hk ht hr h hw hl hz hg hw' (h₁.trans hm)).mpr
    simpa only [face_height] using hv
  have he' : spanLen C y = |T.row.jump (widthMap H x) ⬝ᵥ pole M i| := by
    rw [pole_jump h T.standard.1 hw,← face_jump β,hl.jump,abs_neg,abs_of_pos hg]
  have hp' := he.ahead h i
  rw [← vertical h T.standard.1] at hh hp'
  exact hS (Bell.near ht hr he rfl hx hf.1 hc hf.2 hj hd he' hg (by linarith only [hg,h₁])
    (div_mul_cancel₀ _ hg.ne').symm.le
    hm (h₁.trans hm) hh hp' ha₀ ha₁ hu hb he₀)


end Bell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
