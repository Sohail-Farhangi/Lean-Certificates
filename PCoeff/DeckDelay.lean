module

public import PCoeff.DeckPreserve
public import PCoeff.DeckCoda
public import PCoeff.DeckRise

/-! # The time cost of a short rotating suffix -/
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


theorem delay (hx : Entrance T x z) (h : Walk T.row l q) (hw : Widths l x y)
    (hn : ¬ Signed q (undo l f)) (ht : 0 ≤ height T.row z ⬝ᵥ f)
    (hq : q = orient σ (A++[i]) (B++i::W)) (hw' : W ≠ []) :
    height q (undo l z) i * (y i - |T.row.jump x ⬝ᵥ f| - spanLen W y) ≤
      (height T.row z ⬝ᵥ f) * spanLen W y + (k+1) * missed T.row x f := by
  have hp := h.valid T.standard.1
  have hz := hx.ahead h
  have hy := (h.width_iff.mp hw).1
  have h₀ : 0 ≤ missed T.row x f := measureReal_nonneg
  apply coda (hz i) (Order.span_pos hy hw') h₀ ht
  intro n₀ hh
  obtain ⟨hw₁,hi,J,hg⟩ := laps hp hq n₀
  have hh' := pos_of_mul_pos_right (h₀.trans_lt hh) (hz i).le
  obtain ⟨hw₂,hv,he⟩ := sizes hg hi hy (by linarith only [hh',abs_nonneg (T.row.jump x ⬝ᵥ f)])
  have h₁ : height q (undo (l++J) z) i = height q (undo l z) i := by
    rw [← vertical (h.append hg.1) T.standard.1,lap_pole hg hi,vertical h T.standard.1]
  have hp' : Terminal q.top i ∨ Terminal q.bottom i := by
    rw [hq]
    cases σ
    · exact Or.inl ⟨A,rfl⟩
    · exact Or.inr ⟨A,rfl⟩
  apply lap_sum hw₁ h₀
  intro m hm
  have hb := preserved hx h hw hp' hn ht hg.1 hw₂ (lap_pole hg hi) (by rwa [h₁,hv]) m
  rw [undo_append h hg.1,lap_rise hp hg hw₁ hm,he m hm] at hb
  exact le_trans (mul_le_mul_of_nonneg_right
    (sub_le_sub (le_add_of_nonneg_left (hz m).le) le_rfl) (hy m).le) hb

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
