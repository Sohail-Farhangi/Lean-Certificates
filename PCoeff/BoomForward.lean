module

public import PCoeff.BoomFuel

/-! # Changes in finite rank when the marked label does not win -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}


theorem restore (hw : Widths l y Y) (ha : ¬ rival q i d y) (hb : rival r j d Y) :
    fuel r j d Y < fuel q i d y := by
  have hh := Finset.card_le_card (live_le d hw)
  rw [fuel,fuel,ite_eq_right ha,ite_eq_left hb]
  omega

theorem reserve (h : Ends q i j) (hl : y j < d) : ¬ rival q i d y := by
  rintro ⟨m,n,hne,hh,hm⟩
  rcases hh.eq_or_swap h with ⟨heq,_⟩|⟨heq,_⟩
  · exact hne heq
  rw [heq] at hm
  exact hl.not_ge hm

theorem forward (h : Step q e r) (hw : WidthStep e y Y) (hne : i ≠ e.winner) :
    fuel r i d Y ≤ fuel q i d y := by
  have ht : Widths [e] y Y := ⟨Y,hw,(h.width_iff.mp hw).1,rfl⟩
  have hh := Finset.card_le_card (live_le d ht)
  by_cases ha : rival q i d y
  · have hj : d ≤ y e.winner := by
      obtain ⟨j,w,_,hj,hj'⟩ := ha
      rcases hj.eq_or_swap h.ends with ⟨heq,_⟩|⟨heq,_⟩
      · rwa [heq] at hj'
      rw [heq] at hj'
      exact hj'.trans hw.2.1.le
    rcases lt_or_ge (Y e.winner) d with he|he
    · exact (spent ht hj he).le
    obtain ⟨w,_,hw'⟩ := h.carries
    have hb : rival r i d Y := ⟨_,w,hne.symm,hw',he⟩
    rw [fuel,fuel,ite_eq_left hb,ite_eq_left ha]
    omega
  rw [fuel,fuel,ite_eq_right ha]
  split <;> omega

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
