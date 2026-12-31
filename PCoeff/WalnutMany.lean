module

public import PCoeff.WalnutClipped
public import PCoeff.WrenTarget

/-! # Combining the ordered payments with the total width spent -/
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

theorem many (hr : Wren.Run p e W x y v z) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (hv : ∀ i, 0 < v i) (h₁ : v ≤ z) (ha : z ⬝ᵥ y = v ⬝ᵥ x)
    (hD : 0 < D) (ht : 0 < t) (hE : E₀ ≤ t*D) (hA : 1 ≤ A₃)
    (hm : D < y m) (hm' : v m < z m)
    (hh : D ≤ x e.winner - |p.jump x e.winner| →
      v e.winner*(x e.winner - |p.jump x e.winner|) ≤ A₃*E₀) :
    z m - v m ≤ 2*v e.winner + A₃*t := by
  have h₀ : m ∈ W := by
    by_contra hn
    exact hm'.ne (hr.rest _ hn).symm
  have hg : D < |p.jump x e.winner| := by
    obtain ⟨A,B,hp'⟩ := hr.shape
    rw [Helm.gap hp hp' hx,spanLen,← List.sum_toFinset _ hr.simple]
    rw [hr.widths _ (by rintro rfl; exact hr.alone h₀)] at hm
    exact hm.trans_le (Finset.single_le_sum (f:=x) (fun i _ ↦ (hx i).le)
      (List.mem_toFinset.mpr h₀))
  have h₁' : D ≤ y e.winner + y m :=
    hm.le.trans (le_add_of_nonneg_left (hy _).le)
  exact run_bound hD ht hE hA (hv _) h₁' hg (hr.target hp hx hy h₁ ha h₀) hh

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
