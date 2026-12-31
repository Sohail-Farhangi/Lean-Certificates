module

public import PCoeff.JuniperEntry
public import PCoeff.JuniperBarred

/-! # Controlling all thin area by a balanced terminal pair -/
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



theorem Double.bound (P₀ : Double r Y (undo N z) i j d t)
    (hc : Survey T H x z f d R u) (hd : d ≤ T.eps)
    (hu : Riding.Ria.uniform (product ℝ T.R) b)
    (hN : Walk T.row N r) (hw' : Widths N (widthMap H x) Y) (hp : N <+: spell H)
    (ht : 4*(wallRate T*u) < t*d)
    (hw₀ : toll₀ k b*d ≤ Y i) (ha : toll₀ k b*u ≤ Y i*height r (undo N z) i)
    (hm : t*Y m ≤ 4*(wallRate T*u)) :
    Y m*height r (undo N z) m < expense k b*(wallRate T*u) := by
  have h₀ : d ≤ wallRate T*u := by
    rw [hc.shift]
    have hr := rate_bound hc.entrance hc.rate hc.win.2 rfl
    exact (le_add_of_nonneg_right (show 0 ≤ volumeLoss T.row (widthMap H x) f
      (T.row.jump (widthMap H x) ⬝ᵥ f) from measureReal_nonneg)).trans hr
  have h₁ := hc.pos.trans_le h₀
  have h₂ : 1 < t := lt_of_mul_lt_mul_right
    (by linarith only [h₀,h₁,ht] : 1*d < t*d) hc.pos.le
  have h₃ := zero_lt_one.trans h₂
  let D := 4*(wallRate T*u)/t
  have hD : D < d := (div_lt_iff₀' h₃).mpr ht
  have hD' : 0 < D := div_pos (by positivity) h₃
  have he : t*D = 4*(wallRate T*u) := mul_div_cancel₀ _ h₃.ne'
  have hb : 2*(wallRate T*u) < t*D := by linarith only [he,h₁]
  have hg := P₀.guard hc hN hw' h₃ hD.le hb
  have h₄ := mul_nonneg (zero_le_one.trans (tolls k b).1) (mul_nonneg zero_le_two h₁.le)
  rcases reserve hc.entrance hN hw' hg hD' (by linarith only [h₂]) h₄ with hl|⟨w,hw⟩
  · exact entry (hN.width_iff.mp hw').1 (hc.entrance.ahead hN) h₃ he hm hl
  exact (P₀.barred hc hd hu hN hw' hp h₃ hD hD'.le hb hw₀ ha hw).elim

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
