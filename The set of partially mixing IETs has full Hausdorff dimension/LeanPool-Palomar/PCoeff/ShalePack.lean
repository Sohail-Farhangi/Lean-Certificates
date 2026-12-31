module

public import PCoeff.ShaleThin
public import PCoeff.ShaleAfford

/-! # On a three-wide winner an arbitrarily long thin suffix fits -/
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


theorem pack (hk : 4 ≤ k) (hr : Solitary T.row) (hx : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (ht : q = orient σ (A++[i]) (B++i::(C++W)))
    (ht' : ∀ m ∈ W, y m ≤ d) (hl : 3*d ≤ y i)
    (hb : wallRate T*u < height q (undo l z) i * d) :
    spanLen W y < 2*d ∧ height q (undo l z) i * (spanLen W y-d) ≤ wallRate T*u := by

  have hl' : spanLen W y < y i := by
    induction W generalizing C with
    | nil =>
      rw [show spanLen [] y = 0 by simp [spanLen]]
      exact (h.width_iff.mp hw).1 _
    | cons j W ih =>
      have ht'' : q = orient σ (A++[i]) (B++i::((C++[j])++W)) := by
        rw [List.append_assoc C]; exact ht
      have hW : ∀ m ∈ W, y m ≤ d := fun m hm ↦ ht' m (List.mem_cons_of_mem _ hm)
      have h₁ := thin_bill hk hr hx hu hf h hw hs hd ht'' hW (ih ht'' hW)
      have h₂ := lt_of_mul_lt_mul_left (h₁.trans_lt hb) (hx.ahead h i).le
      rw [show spanLen (j::W) y = y j + spanLen W y by simp [spanLen]]
      linarith only [ht' _ List.mem_cons_self,h₂,hl]
  have h₁ := thin_bill hk hr hx hu hf h hw hs hd ht ht' hl'
  have h₂ := lt_of_mul_lt_mul_left (h₁.trans_lt hb) (hx.ahead h i).le
  exact ⟨by linarith only [h₂],h₁⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
