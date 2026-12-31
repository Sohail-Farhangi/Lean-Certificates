module

public import PCoeff.JuniperBalance

/-! # Keeping a lower bound for the new leading width -/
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


theorem ridge (P₀ : Pivot T H x z f d R u wn q M y i)
    (hL : L ≤ wn 0) (h₀ : 16*R*(wallRate T*u) < 1) :
    |q.jump y i| ≤ (4*Elm.prior wn (level q y (height q (undo M z)) i d R)+1)*d ∨
    ∃ j l Y, Walk q l q ∧ Widths l y Y ∧ (∀ m, m ≠ i → Y m = y m) ∧
      Duo q Y (undo (M++l) z) i j d R ∧ 4*L*d ≤ Y j ∧ Y j < wn (12*k+3)*d := by
  have hc := P₀.survey
  have hp := hc.pos
  have hv := mul_le_mul_of_nonneg_right
    (P₀.ladder.floor (level q y (height q (undo M z)) i d R)) hp.le
  apply or_iff_not_imp_left.mpr
  intro hg
  push Not at hg
  have h₂ : 2*d ≤ |q.jump y i| := by linarith only [hg,hp,hv]
  obtain ⟨m,hm,_,_⟩ := P₀.opening.2.1
  obtain ⟨σ,A,B,W,hq⟩ := orient_ends P₀.valid hm
  rw [Helm.gap P₀.valid hq P₀.pos] at h₂
  obtain ⟨C,j,rfl,hn,hj⟩ := P₀.terminal hq h₂
  have hh : Ends q i j := ⟨σ,A,B++i::C,by simpa [List.append_assoc] using hq⟩
  have h₃ := Elm.surcharge hc h₀ P₀.path P₀.widths P₀.active.1 hh hn hj P₀.opening.2.2
  obtain ⟨N,X,hN,hX,hs,hD,hw⟩ := P₀.duo h₀ hh hn
    (by linarith only [hg,h₃,hp])
  have hi : d ≤ y i := by linarith only [hp,P₀.wide]
  have ht : 0 < (live d y).card := Finset.card_pos.mpr ⟨i,by simp [live,hi]⟩
  have h₄ : 0 < level q y (height q (undo M z)) i d R := by
    unfold Pier.level Pier.count
    omega
  have h₅ := mul_le_mul_of_nonneg_right (hL.trans (P₀.ladder.previous h₄)) hp.le
  have h₆ : 4*L*d ≤ X j := by
    rw [hs j hn.symm]
    linarith only [h₅,hg,h₃,hp]
  exact ⟨j,N,X,hN,hX,hs,hD,h₆,hw.trans_le (mul_le_mul_of_nonneg_right
    (P₀.ladder.mono (Pier.ceiling ..)) hp.le)⟩

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
