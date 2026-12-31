module

public import PCoeff.WalnutOmitted

/-! # Clipped clearance bounds the height of the earlier winner -/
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

theorem clipped (h : Charges σ q y v m t d E₀) (hs : points σ (q.jump y m))
    (hc : 0 < D) (hd : D ≤ d) (ht : 0 < t) (hb : E₀ < t*D)
    (hw : D ≤ y m - |q.jump y m|) :
    height q v m * min (y m - |q.jump y m|) d ≤ E₀ := by
  have h₁ := le_min hw hd
  have h₂ := h.space (hc.le.trans h₁) (min_le_right ..) hs
    (le_sub_iff_add_le.mp (min_le_left ..))
  have h₃ := hb.trans_le (mul_le_mul_of_nonneg_left h₁ ht.le)
  rw [min_mul_of_nonneg _ _ (hc.le.trans h₁),min_le_iff] at h₂
  exact h₂.resolve_left h₃.not_ge

theorem run_bound (hD : 0 < D) (ht : 0 < t) (hE : E₀ ≤ t*D)
    (hA : 1 ≤ A₃) (hv : 0 < a) (hy : D ≤ b) (hg : D < g)
    (hs : (c-a)*g ≤ a*(s-b))
    (hh : D ≤ s-g → a*(s-g) ≤ A₃*E₀) : c ≤ 2*a+A₃*t := by
  have h₁ := zero_le_one.trans hA
  have h₂ := hD.trans hg
  apply le_of_mul_le_mul_right _ h₂
  rcases le_or_gt D (s-g) with ha|ha
  · have h₃ := mul_le_mul_of_nonneg_left (hE.trans
      (mul_le_mul_of_nonneg_left hg.le ht.le)) h₁
    linarith only [hs,hh ha,h₃,mul_pos hv (hD.trans_le hy),mul_pos hv h₂]
  have h₄ := mul_le_mul_of_nonneg_left (ha.le.trans hy) hv.le
  linarith only [hs,h₄,mul_pos hv (hD.trans_le hy),mul_nonneg (mul_nonneg h₁ ht.le) h₂.le]

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
