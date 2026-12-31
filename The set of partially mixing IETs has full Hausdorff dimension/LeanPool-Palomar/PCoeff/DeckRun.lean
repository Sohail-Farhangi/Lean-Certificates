module

public import PCoeff.DeckWing
public import PCoeff.SuffixRotate

/-! # An affordable final segment of the losing row -/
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

namespace Deck
open RankBand Tide


theorem sweep (hp : p.Valid) (ht : p = orient σ (A++[i]) (B++i::(C++W))) :
    i ∉ W ∧ ∃ q, Walk p (arrows σ i W.reverse) q := by
  have hn := (hp.losing σ).1
  rw [ht,losing_orient] at hn
  have hb : i ∉ B := fun h ↦ hn.disjoint h List.mem_cons_self
  have hw := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  rw [List.mem_append,not_or] at hw
  have hh := walk_run σ i A B C W.reverse hb hw.1 (by simpa using hw.2)
  refine ⟨hw.2,orient σ (A++[i]) (B++i::(W++C)),?_⟩
  rw [ht]
  simpa only [List.reverse_reverse] using hh

theorem sweep_fit (h : Walk p (arrows σ i W.reverse) q) (hy : ∀ m, 0 < y m)
    (hi : i ∉ W) (hl : spanLen W y < y i) :
    ∃ X, Widths (arrows σ i W.reverse) y X ∧ ∀ m ∈ W, y m = X m := by
  let X := Function.update y i (y i - spanLen W y)
  have he (m) (hm : m ∈ W) : y m = X m :=
    (Function.update_of_ne (show m ≠ i by rintro rfl; contradiction) ..).symm
  refine ⟨X,h.width_iff.mpr ⟨?_,?_⟩,he⟩
  · intro m
    by_cases hm : m = i
    · subst m; simpa [X] using sub_pos.mpr hl
    simpa [X,hm] using hy m
  funext m
  by_cases hm : m = i
  · subst m
    rw [run_self _ (by simpa using hi : i ∉ W.reverse),
      show spanLen W.reverse X = spanLen W X by simp [spanLen],← spanLen_congr he]
    simp [X]
  rw [run_other _ hm]
  simp [X,hm]

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
