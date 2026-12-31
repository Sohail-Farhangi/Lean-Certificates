module

public import PCoeff.WalnutStake

/-! # Constructing the trimmed terminal data from a large enough width -/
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
namespace Walnut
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

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}

open Pine
variable {p₁ : Rows (Fin k)} {v₁ : Space k} {H₀ : ℝ}


open Juniper

open Acorn Hazel Maple
variable {P₀ : ℝ} {A₃ E₃ H₃ S₃ : ℝ}

theorem ground (hc : Survey T H x z f d R u)
    (hu : 0 < u) (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1)
    (h₀ : 16*R*(wallRate T*u) < 1) (h₁ : 8*k*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y) (hM : M <+: spell H)
    (he : Ends q i o) (hg : |q.jump y i| ≤ N₀*d)
    (hl : Pier.lit (height q (undo M z)) i d R)
    (hy : stake k a b N₀*d ≤ y i) (hs : |q.jump y i| + d ≤ y i)
    (hC : Clean M i) :
    ∃ D σ, Ground T H x z f d R u b N₀ D (height q (undo M z) i) q M y i σ := by
  obtain ⟨h₂,h₃,h₄,h₅,_⟩ := stake_parts k a b N₀
  have h₆ := hc.pos
  obtain ⟨ht₀,D,hD,hD',hk,h₇⟩ := mesh hc h₀ h₁ hl
  have h₈ := (mul_lt_mul_of_pos_right h₂ h₆).trans_le hy
  have h₉ := (mul_le_mul_of_nonneg_right h₄ h₆.le).trans hy
  have ha' := (mul_le_mul_of_nonneg_right h₅ h₆.le).trans hy
  have h₁₀ : k*(32*u) < y i*height q (undo M z) i := by
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right h₃ hu).trans_le (Rowan.mass hc h hl
      (zero_le_one.trans ((due_large ..).trans h₄)) hy)
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends (h.valid T.standard.1) he
  exact ⟨D,σ,hc,hd,hb,h,hw,hM,hC,points_at (h.valid T.standard.1)
    (h.width_iff.mp hw).1 hq,by rwa [add_comm],rfl,ht₀,hD,hD',hk,h₇,h₈,
    Walnut.above hc hd ht hb hr h₀ h hw hM he hg hl h₈.le h₁₀,
    h₉,Rowan.mass hc h hl (zero_le_one.trans (due_large ..)) h₉,ha',
    Rowan.mass hc h hl (zero_le_one.trans (tolls ..).1) ha'⟩

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
