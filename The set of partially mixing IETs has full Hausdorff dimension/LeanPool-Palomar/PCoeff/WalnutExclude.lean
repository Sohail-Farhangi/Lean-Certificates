module

public import PCoeff.WalnutMake

/-! # Exclusion of any sufficiently wide terminal with a bounded jump -/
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

theorem exclude (hc : Survey T H x z f d R u)
    (ha : 0 < a) (hu : 0 < u) (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1)
    (h₀ : 16*R*(wallRate T*u) < 1) (h₁ : 8*k*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y) (hM : M <+: spell H)
    (he : Ends q i o) (hg' : 0 < |q.jump y i|) (hg : |q.jump y i| ≤ N₀*d)
    (hl : Pier.lit (height q (undo M z)) i d R)
    (hy : stake k a b N₀*d ≤ y i) (hs : |q.jump y i| + d ≤ y i)
    (hz : z ∈ inlet T.row T.L) (hp : Pin H x z f δ)
    (ht' : δ ≤ d*(height T.row z ⬝ᵥ f))
    (hh : Bell.Wall T a δ R' u 16 N₀ (widthMap H x) z)
    (hD : tax k b N₀*(2*wallRate T) ≤ E₃) (hB : 2*ceilingArea k b N₀*wallRate T ≤ E₃)
    (hR : k*(2*E₃) ≤ (Speed.length T.L)⁻¹*R') (hR' : 0 ≤ R') : False := by
  obtain ⟨r,J,Y,j,hJ,hC,h',hw',he',hi,h₂,h₃⟩ := Hazel.origin h T.standard.1 hw he z
  have hl' : Pier.lit (height r (undo J z)) i d R := by rwa [Pier.lit,h₂]
  have hg₁ : |r.jump Y i| ≤ N₀*d := by rwa [h₃]
  have hg₂ : 0 < |r.jump Y i| := by rwa [h₃]
  have hs' : |r.jump Y i| + d ≤ Y i := by rw [h₃]; exact hs.trans hi
  obtain ⟨D,σ,Z⟩ := Walnut.ground hc hu hd ht hb hr h₀ h₁ h' hw' (hJ.trans hM)
    he' hg₁ hl' (hy.trans hi) hs' hC
  obtain ⟨_,_,_,_,h₄,h₅,h₆⟩ := stake_parts k a b N₀
  have h₇ {c : ℝ} (hc' : c ≤ stake k a b N₀) : c*d ≤ Y i :=
    (mul_le_mul_of_nonneg_right hc' hc.pos.le).trans (hy.trans hi)
  have h₈ := Pine.small ha hc.pos (hc.entrance.ahead h' i) hg₁ (h₇ h₆)
    (Pine.area hc.entrance h' hw' i)
  have h₉ := hc.room h' hl' (y:=Y) (by
    linarith only [Z.broad,hc.pos,mul_le_mul_of_nonneg_right (barrier_large k b N₀) hc.pos.le])
  refine Z.impossible hz hp ht' hh ⟨h',hw',⟨j,he'⟩,hg₂,hg₁,h₇ h₅,h₈,h₉⟩ hl' ?_ hD hB hR hR'
  have h₁₀ := zero_lt_one.trans_le (ceiling_one k b N₀)
  exact (mul_le_mul_of_nonneg_left hg₁ (by positivity : 0 ≤ 16*ceilingCost k b N₀)).trans
    (by rw [← mul_assoc]; exact h₇ h₄)

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
