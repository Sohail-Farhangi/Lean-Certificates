module

public import PCoeff.PineOuter

/-! # Height and width product for every thin competitor at a change of winner -/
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


theorem extra (P₀ : Duo q y (undo M z) i j d R)
    (hc : Survey T H x z f d R u)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hm : y m < d) (ha : 2*(wallRate T*u) < y m * height q (undo M z) m) :
    height q (undo M z) j*y m ≤ 2*(wallRate T*u) := by
  have hd := hc.pos
  have hp := h.valid T.standard.1
  have hy := (h.width_iff.mp hw).1
  have h₁ : i ≠ m := by rintro rfl; linarith only [P₀.broad,hd,hm]
  have h₂ : j ≠ m := by rintro rfl; linarith only [P₀.gap,P₀.fits,hd,hm]
  obtain ⟨σ,A,B,W,hq,hi⟩ := Elm.facing hp P₀.ends P₀.ne
  have ht := P₀.fits
  rw [Helm.gap hp hq hy] at ht
  by_cases h₃ : m ∈ W
  · have hh := Elm.Tall.rest hc h hw P₀.tall hq hi (by linarith only [P₀.broad,hd])
      (by linarith only [ht,hd])
    have hn := (hp.losing σ).1
    rw [hq,losing_orient] at hn
    have hW := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
    have h₄ : y m ≤ spanLen W y - y i := by
      rw [spanLen,← List.sum_toFinset _ hW,
        ← Finset.sum_erase_add _ y (List.mem_toFinset.mpr hi),add_sub_cancel_right]
      exact Finset.single_le_sum (fun l _ ↦ (hy l).le)
        (Finset.mem_erase.mpr ⟨h₁.symm,List.mem_toFinset.mpr h₃⟩)
    exact ((mul_le_mul_of_nonneg_left h₄ (hc.entrance.ahead h j).le).trans hh).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_two.trans (wallRate_large T).le) hc.rate)
        one_le_two)
  have h₅ := outer hc.size hc.solitary hc.entrance hc.rate hc.win.2 hc.shift hd h hw h₂ hq
    (by linarith only [ht,hd]) h₃
  rw [min_eq_left hm.le] at h₅
  rcases le_total (height q (undo M z) j) (height q (undo M z) m) with hl|hl
  · rwa [min_eq_left hl] at h₅
  rw [min_eq_right hl,mul_comm] at h₅
  exact (ha.not_ge h₅).elim

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
