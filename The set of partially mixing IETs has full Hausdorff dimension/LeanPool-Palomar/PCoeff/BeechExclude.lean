module

public import PCoeff.BeechFaces
public import PCoeff.SoundInitial

/-! # Exclusion of separated large active columns -/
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
namespace Beech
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

open Birch

theorem exclude (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps)
    (h₁ : Column T (widthMap H x) z d a u N₀ q M y i)
    (h₂ : Column T (widthMap H x) z d a u N₀ r (M++l) Y j)
    (h : Walk q l r) (hw : Widths l y Y) (hi : i ∉ itinerary l j)
    (hu : u ∈ Icc (0:ℝ) (1/40)) (ht : 0 < height T.row z ⬝ᵥ f)
    (hk : k < N₀) (hF : Bower.FreePair |q.jump y i| |r.jump Y j|)
    (ha₁ : 7680*Riding.Sound.reach k N₀*u ≤ y i*height q (undo M z) i)
    (ha₂ : 7680*Riding.Sound.reach k N₀*u ≤ Y j*height r (undo (M++l) z) j)
    (ha : 10*u ≤ y i*height q (undo M z) i)
    (hb : 10*u ≤ Y j*height r (undo (M++l) z) j)
    (hn : ¬ Signed q (undo M f)) (hn' : ¬ Signed r (undo (M++l) f)) :
    False := by
  obtain ⟨_,hR,_⟩ := T.toChanneled.room he.wide he.tall
  have h₀ := T.toChanneled.bounds he.wide he.tall
  have hA := T.small.trans_le h₀.2.2.1
  have hC := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀.2.2.2 (by norm_num : (0:ℝ) ≤ 7680))
      (Nat.cast_nonneg (α:=ℝ) (Riding.Sound.reach k N₀))) hu.1
  rw [mul_one] at hC
  subst d
  exact Riding.Sound.initial hR hA hd' hf.2 h₁.path h₁.widths h hw hi
    (ready he hf rfl hd hu.1 h₁ ha hn) (ready he hf rfl hd hu.1 h₂ hb hn')
    (faces (h₁.path.valid T.standard.1) h₁.edge h₁.open_gap) hk hF h₁.gap h₂.gap
    h₁.broad h₂.broad ht hu.2 (hC.trans ha₁) (hC.trans ha₂)

end Beech

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
