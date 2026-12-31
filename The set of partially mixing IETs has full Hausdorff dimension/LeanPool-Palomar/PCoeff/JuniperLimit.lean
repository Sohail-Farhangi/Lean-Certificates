module

public import PCoeff.JuniperBalance
public import PCoeff.JuniperApply

/-! # A thin competitor cannot coexist with a balanced change of winner -/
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



theorem limit (P₀ : Duo q y (undo M z) i j d R)
    (hc : Survey T H x z f d R u) (hd : d ≤ T.eps)
    (hu : Riding.Ria.uniform (product ℝ T.R) b)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (h₀ : 16*R*(wallRate T*u) < 1)
    (hl : 4*toll₀ k b*d ≤ y j)
    (hm : y m < d) (hm' : height q (undo M z) j*y m ≤ 2*(wallRate T*u)) :
    y m*height q (undo M z) m < expense k b*(wallRate T*u) := by
  have hp := hc.pos
  have hv := h.valid T.standard.1
  have hy := (h.width_iff.mp hw).1
  have hb := Elm.surcharge hc h₀ h hw P₀.tall P₀.ends P₀.ne
    (by linarith only [P₀.broad,hp]) P₀.fits
  obtain ⟨l,Y,h₁,h₂,hs,h₃,h₄,h₅,h₆⟩ := balance P₀ hv hy (hc.entrance.ahead h) hp hb hl
  have h₇ := h.append h₁
  have h₈ := Cliff.widen h hw h₁ h₂
  have ht := P₀.tall
  have h₉ : 4*(wallRate T*u) < height q (undo M z) j*d := by
    apply lt_of_mul_lt_mul_left _ hc.large
    unfold Pier.lit at ht
    linarith only [ht,h₀]
  have he := hs m (by rintro rfl; linarith only [P₀.gap,P₀.fits,hm,hp])
  have h₁₀ : height q (undo M z) j * Y m ≤ 4*(wallRate T*u) := by
    rw [he]
    linarith only [hm',mul_pos (hc.entrance.ahead h j) (hy m)]
  rw [← undo_append h h₁] at h₃
  have h₁₁ := height_mono h₁ hv (undo_cone h T.standard.1
    (source_base T.cut T.standard hc.entrance.tall).1) m
  rw [← undo_append h h₁] at h₁₁
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₁₁ (hy m).le) ?_
  rw [← he]
  rcases h₆ with H₁|H₂
  · exact h₃.apply hc hd hu h₇ h₈ h₉ ht h₄ H₁ h₁₀
  exact h₃.swap.apply hc hd hu h₇ h₈ h₉ ht h₅ H₂ h₁₀

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
