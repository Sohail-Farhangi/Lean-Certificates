module

public import PCoeff.DeckWing
public import PCoeff.TourInverse

/-! # Repeated rotations along an entire suffix -/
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


variable {n₀ : ℕ}

theorem laps (hp : p.Valid) (ht : p = orient σ (A++[i]) (B++i::W)) (n₀ : ℕ) :
    W.Nodup ∧ i ∉ W ∧ ∃ J, growsAt p i W n₀ J := by
  have hn := (hp.losing σ).1
  rw [ht,losing_orient] at hn
  have hb : i ∉ B := fun h ↦ hn.disjoint h List.mem_cons_self
  have hw := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  have hh := walk_run σ i A B [] W.reverse hb (by simp) (by simpa using hw.1)
  refine ⟨hw.2,hw.1,powers (s:=σ) ?_ hw.1 n₀⟩
  rw [ht]
  simpa using hh

theorem sizes (hg : growsAt p i W n₀ J) (hi : i ∉ W)
    (hy : ∀ m, 0 < y m) (hl : (n₀:ℝ)*spanLen W y < y i) :
    Widths J y (undo J y) ∧ undo J y i = y i - n₀*spanLen W y ∧
    ∀ m ∈ W, undo J y m = y m := by
  have ht : undo J y i = y i - n₀*spanLen W y := by
    rw [hg.inv hi]
    simp [Order.atom,sub_eq_add_neg]
  have he (m) (hm : m ≠ i) : undo J y m = y m := by
    rw [hg.inv hi]
    simp [Order.atom,hm]
  refine ⟨hg.1.width_iff.mpr ⟨?_,(cancel hg.1 y).symm⟩,ht,
    fun m hm ↦ he _ (by rintro rfl; contradiction)⟩
  intro m
  by_cases hm : m = i
  · subst m
    rwa [ht,sub_pos]
  rw [he m hm]
  exact hy m

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
