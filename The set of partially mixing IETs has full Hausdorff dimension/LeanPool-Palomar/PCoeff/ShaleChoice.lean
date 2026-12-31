module

public import PCoeff.ShaleShort

/-! # The entire opposite suffix at a tall terminal -/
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


def Alternative (q : Rows (Fin k)) (i : Fin k) (W : List (Fin k))
    (y v : Space k) (d R b : ℝ) :=
  ((∀ m ∈ W, y m < d) ∧ spanLen W y < 2*d ∧ height q v i * (spanLen W y-d) ≤ b) ∨
  ∃ C j V, W = (C++[j])++V ∧ d ≤ y j ∧ i ≠ j ∧
    (∀ m ∈ V, y m < d) ∧ spanLen V y < 2*d ∧ height q v i * (spanLen V y-d) ≤ b ∧
    y i < y j + spanLen V y + d ∧ R * (height q v j * d) < 1

theorem Chill.choice (hc : Chill T x z f d R u) (hk : 4 ≤ k) (hr : Solitary T.row) (hu : 0 ≤ u)
    (hf : Above T.row x z f (1-u)) (h : Walk T.row l q)
    (hw : Widths l x y) (hn : ¬ Signed q (undo l f))
    (hh : WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u))
    (hq : q = orient σ (A++[i]) (B++i::W)) (hi : 1 ≤ R * (height q (undo l z) i * d))
    (hb : wallRate T*u < height q (undo l z) i * d) (hl : 4*d ≤ y i) :
    Alternative q i W y (undo l z) d R (wallRate T*u) := by

  have hl' : 3*d ≤ y i := by linarith only [hc.pos,hl]
  by_cases hu' : ∃ m ∈ W, d ≤ y m
  · obtain ⟨C,j,V,rfl,hj,hV⟩ := last_broad hu'
    obtain ⟨hne,hv⟩ := distinct (h.valid T.standard.1) hq
    have hv' (m) (hm : m ∈ V) := (hV m hm).le
    obtain ⟨hg,h₁⟩ := pack hk hr hc.entrance hu hf h hw hc.shift hc.pos hq hv' hl' hb
    have h₂ (m) (hm : m ∈ V) := (hv' m hm).trans (le_mul_of_one_le_left hc.pos.le hc.large)
    have h₃ := hc.payment.trans_lt hb
    have h₄ := hc.barrier h hw hn hh hq hne hi h₃ hj h₂
    exact .inr ⟨C,j,V,rfl,hj,hne,hV,hg,h₁,by rwa [add_comm (y j)],hc.short h hw hn hh hq
      hne hv hi h₃ hj h₂ (by linarith only [hg,hl])⟩
  push Not at hu'
  exact .inl ⟨hu',pack hk hr hc.entrance hu hf h hw hc.shift hc.pos (C:=[]) hq
    (fun m hm ↦ (hu' m hm).le) hl' hb⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
