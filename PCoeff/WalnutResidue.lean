module

public import PCoeff.WalnutBill

/-! # Clipping the width when only a small gap is left -/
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

theorem residue_bound (hc : Charges σ q y v m t d E₀) (ht : 0 < t)
    (hD : t*D = 4*E₀) (hd : D ≤ d) (hm : D < y m)
    (h₁ : |q.jump y m| ≤ d/2) (h₂ : |q.jump y m| ≤ y m/2)
    (he : 0 < E₀) (hv : v ∈ cone q) :
    height q v m*min (y m) d ≤ 2*E₀ := by
  have hh : |q.jump y m| ≤ min (y m) d/2 := by
    rw [le_div_iff₀ zero_lt_two]
    exact le_min ((le_div_iff₀ zero_lt_two).mp h₂) ((le_div_iff₀ zero_lt_two).mp h₁)
  have ha := hc.residual (by linarith only [hh,abs_nonneg (q.jump y m)])
  have hv' : 0 ≤ min t (height q v m) := by
    have h' := height_nn hv m
    exact le_min ht.le h'
  have h₃ : min t (height q v m)*min (y m) d ≤ 2*E₀ := by
    linarith only [ha,mul_le_mul_of_nonneg_left hh hv']
  have h₄ := mul_le_mul_of_nonneg_left (le_min hm.le hd) ht.le
  rw [min_mul_of_nonneg _ _ (le_min (by linarith only [h₂,abs_nonneg (q.jump y m)])
    (by linarith only [h₁,abs_nonneg (q.jump y m)])),min_le_iff] at h₃
  exact h₃.resolve_left (by linarith only [he,hD,h₄])

end Walnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
