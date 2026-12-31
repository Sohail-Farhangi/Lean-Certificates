module

public import PCoeff.DeckLast

/-! # Summing the upper prices at the final lap -/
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


theorem lap_sum (hw : W.Nodup) (h0 : 0 ≤ F₁)
    (hb : ∀ m ∈ W, (a - t)*y m ≤ F₁) :
    (a - t)*spanLen W y ≤ k*F₁ := by
  rw [spanLen,← List.sum_toFinset _ hw, Finset.mul_sum]
  calc
    _ ≤ ∑ _m ∈ W.toFinset, F₁ := Finset.sum_le_sum (fun m hm ↦ hb m (List.mem_toFinset.mp hm))
    _ = W.toFinset.card * F₁ := by simp
    _ ≤ k*F₁ := by
      have hle : W.toFinset.card ≤ k := by simpa using Finset.card_le_univ W.toFinset
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h0

theorem coda (ha : 0 < a) (hg : 0 < g) (h0 : 0 ≤ F₁) (ht : 0 ≤ t)
    (h : ∀ n₀ : ℕ, F₁ < a*(b-n₀*g-d) → (n₀*a-t)*g ≤ k*F₁) :
    a * (b - d - g) ≤ t * g + (k+1) * F₁ := by
  rcases le_or_gt (a*(b-d)) F₁ with hb|hb
  · linarith only [hb,mul_nonneg ht hg.le,mul_nonneg ha.le hg.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) h0]
  obtain ⟨n,hn,hl⟩ := final_lap ha hg h0 hb
  linarith only [h n hn,hl]

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
