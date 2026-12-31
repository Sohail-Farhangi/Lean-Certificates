module

public import PCoeff.DeckLaps
public import PCoeff.DeckSign

/-! # Pole and height bookkeeping through a rotation block -/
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

open Harbor Flint
variable {n₀ : ℕ} {F₁ : ℝ}


theorem lap_pole (hg : growsAt p i W n₀ J) (hi : i ∉ W) :
    pole (l++J) i = pole l i := by
  have hz : spanLen W (Pi.single i 1 : Space k) = 0 := (Ink.blank (fun m hm ↦ by
    have hmi : m ≠ i := by rintro rfl; contradiction
    simp [hmi])).1
  rw [pole,pole,product_append,← mulVec_mulVec,hg.2,hz,mul_zero,zero_smul,add_zero]

theorem lap_rise (hp : p.Valid) (hg : growsAt p i W n₀ J)
    (hn : W.Nodup) (hm : m ∈ W) :
    height p (undo J z) m = height p z m + n₀*height p z i := by
  have ho : spanLen W (Pi.single m 1 : Space k) = 1 := by
    rw [spanLen,← List.sum_toFinset _ hn]
    simp [Pi.single_apply,hm]
  have he : Order.atom i = (Pi.single i 1 : Space k) := by
    ext m
    simp [Order.atom,Pi.single_apply]
  rw [← vertical hg.1 hp,pole,hg.2,ho,mul_one,he,dotProduct_add,dotProduct_smul,
    dotProduct_single,dotProduct_single,mul_one,mul_one,smul_eq_mul]

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
