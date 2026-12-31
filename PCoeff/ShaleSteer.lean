module

public import PCoeff.ShaleInside

/-! # Realizing every affordable final segment of a rotation -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem steer (hp : q.Valid) (hy : ∀ m, 0 < y m)
    (hq : q = orient σ (A++[i]) (B++i::(C++W))) (hl : spanLen W y < y i) :
    i ∉ W ∧ ∃ Y, Walk q (arrows σ i W.reverse)
      (orient σ (A++[i]) (B++i::(W++C))) ∧ Widths (arrows σ i W.reverse) y Y ∧
      Y i = y i - spanLen W y ∧ ∀ m, m ≠ i → Y m = y m := by
  have hn := (hp.losing σ).1
  rw [hq,losing_orient] at hn
  have hb : i ∉ B := fun h ↦ hn.disjoint h List.mem_cons_self
  have hw := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [List.mem_append,not_or] at hw
  have h : Walk q (arrows σ i W.reverse) (orient σ (A++[i]) (B++i::(W++C))) := by
    rw [hq]
    simpa only [List.reverse_reverse] using
      walk_run σ i A B C W.reverse hb hw.1 (by simpa using hw.2)
  obtain ⟨Y,hY,he⟩ := Deck.sweep_fit h hy hw.2 hl
  refine ⟨hw.2,Y,h,hY,?_,?_⟩
  · have ht := congrFun (h.width_iff.mp hY).2 i
    rw [run_self σ (by simpa using hw.2 : i ∉ W.reverse),
      show spanLen W.reverse Y = spanLen W Y by simp [spanLen],← spanLen_congr he] at ht
    exact eq_sub_of_add_eq ht.symm
  intro m hm
  have ht := congrFun (h.width_iff.mp hY).2 m
  rwa [run_other σ hm,eq_comm] at ht

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
