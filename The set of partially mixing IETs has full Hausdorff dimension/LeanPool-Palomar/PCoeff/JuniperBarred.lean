module

public import PCoeff.JuniperOutside
public import PCoeff.JuniperTolls

/-! # Any rich early sweep would be too wide to avoid the final tower -/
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
namespace Juniper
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



theorem Double.barred (P₀ : Double r Y (undo N z) i j d t)
    (hc : Survey T H x z f d R u) (hd : d ≤ T.eps)
    (hu : Riding.Ria.uniform (product ℝ T.R) b)
    (hN : Walk T.row N r) (hw' : Widths N (widthMap H x) Y) (hp : N <+: spell H)
    (ht : 0 < t) (hD : D < d) (hD' : 0 ≤ D) (hb : 2*(wallRate T*u) < t*D)
    (hw₀ : toll₀ k b*d ≤ Y i) (ha : toll₀ k b*u ≤ Y i*height r (undo N z) i) :
    ¬ RegionAt T.row N (widthMap H x) z D (2*t) m (toll₀ k b*(2*(wallRate T*u))) := by
  rintro ⟨q,M,y,o,hM,h,hw,ho,hm,hg,hg',_,hs⟩
  obtain ⟨l,rfl,hl⟩ := h.rest hN hw hw' hM.length_le
  have hY := Cape.later h hw hl hw'
  have hv := h.valid T.standard.1
  have h₁ := hD.trans_le P₀.left
  have h₂ := hD.trans_le P₀.right
  have hn := Poplar.away hv ho hg hl hY P₀.ends P₀.ne h₁ h₂
  have hn' := Poplar.away hv ho hg hl hY P₀.ends.swap P₀.ne.symm h₂ h₁
  have hi := Bank.Trove.avoid hv ho hg hl hY hn h₁
  have hj := Bank.Trove.avoid hv ho hg hl hY hn' h₂
  have hout := P₀.outside hc h hw hl hY hi hj
    (hb.trans_le (mul_le_mul_of_nonneg_left (le_min hm.le hD.le) ht.le))
  have hpos := hc.entrance.ahead h m
  have hbudget := hs.trans_le (mul_le_mul_of_nonneg_right (sub_le_self _ hD') hpos.le)
  obtain ⟨hL,hf,hc'⟩ := tolls k b
  have hy := distant hpos hL (hD'.trans hm.le) hout hbudget
  have h₃ : u ≤ 2*(wallRate T*u) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hc.rate (by linarith only [wallRate_large T])
  have h₄ := (mul_le_mul_of_nonneg_right hc' hc.rate).trans
    (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hL))
  have h₅ := mul_le_mul_of_nonneg_right hf hc.pos.le
  have h₆ := hg'.trans (mul_le_mul_of_nonneg_left hD.le (Nat.cast_nonneg (α:=ℝ) k))
  exact ((mul_le_mul_of_nonneg_right hc' hc.rate).trans ha).not_gt
    (Fir.absent hc.entrance hc.solitary hc.exit hc.win hc.rate hc.shift hd hu
      h hw ho h₆ (h₅.trans hy) (h₄.trans hbudget.le) hl hY hp hn hi (h₅.trans hw₀))

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
