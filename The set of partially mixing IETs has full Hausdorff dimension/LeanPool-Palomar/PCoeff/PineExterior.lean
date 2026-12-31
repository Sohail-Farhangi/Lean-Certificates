module

public import PCoeff.PineOuter
public import PCoeff.TorchSeparate

/-! # Exterior rivals to a long sweep cannot have intermediate widths -/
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
namespace Pine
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


theorem exterior (hc : Survey T H x z f d R u)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Pier.lit (height q (undo M z)) i d R)
    (hij : i ≠ j) (hq : q = orient σ (A++[i]) (B++i::W)) (hj : j ∉ W)
    (hg : |q.jump y i| + d ≤ y i) (hB : 1 ≤ B₀) (h₀ : y j ≤ B₀*d)
    (ha : B₀*(2*(wallRate T*u)) < y j * height q (undo M z) j) :
    y j < d ∧ height q (undo M z) i * y j ≤ 2*(wallRate T*u) := by
  have he := hc.entrance
  have hm := mul_nonneg (zero_le_two.trans (wallRate_large T).le) hc.rate
  have h₁ := (le_mul_of_one_le_left (mul_nonneg zero_le_two hm) hB).trans_lt ha
  have h₂ : 2*(wallRate T*u) < height q (undo M z) i*d := by
    apply lt_of_mul_lt_mul_left _ hc.large
    unfold Pier.lit at hl
    linarith only [hl,hc.budget]
  rw [Helm.gap (h.valid T.standard.1) hq (h.width_iff.mp hw).1,add_comm] at hg
  have hh := outer hc.size hc.solitary he hc.rate hc.win.2 hc.shift hc.pos h hw hij hq hg hj
  rcases Torch.separate (he.ahead h i) (he.ahead h j) h₂ h₁ hh with ⟨_,_,h₃⟩|⟨h₃,_,h₄⟩
  · exfalso
    apply ha.not_ge
    calc
      _ ≤ B₀*d*height q (undo M z) j := mul_le_mul_of_nonneg_right h₀ (he.ahead h j).le
      _ = B₀*(height q (undo M z) j*d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hB)
  exact ⟨h₃,h₄⟩

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
