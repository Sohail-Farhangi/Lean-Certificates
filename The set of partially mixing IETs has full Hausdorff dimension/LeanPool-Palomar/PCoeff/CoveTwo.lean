module

public import PCoeff.CoveWall
public import PCoeff.CoveRate

/-! # A scale-free bound on a nonempty short positive word at every two-wide port -/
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


theorem two_broad (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : 0 < u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hij : i ≠ j)
    (hi : |s| ≤ y i) (hj : |s| ≤ y j) (hn : 2*Cove.rest y i j ≤ |s|) :
    ∃ W : List (Fin k), W ≠ [] ∧ W.length ≤ 2*k ∧
      |spanLen W (undo l z)| * |s| ≤ wallRate T * u := by
  let τ := wallRate T * u / |s|
  have ha := wallRate_large T
  have hτ : 0 ≤ τ := div_nonneg (mul_nonneg (by linarith) hu'.le) hd.le
  have he : τ * |s| = wallRate T * u := div_mul_cancel₀ _ hd.ne'
  have hb : Cove.Broad y s u τ i j := by
    refine ⟨hij,hi,hj,by linarith,?_⟩
    linarith only [mul_lt_mul_of_pos_right ha hu',he,mul_le_mul_of_nonneg_right hn hτ]
  obtain ⟨W,hw',hl,hh⟩ := short_wall hk ht hr hx hz hu hf h hw hs hd hτ hb
    ((rate_bound hx hu'.le hf hs).trans_eq he.symm)
  exact ⟨W,hw',hl,(le_div_iff₀ hd).mp hh⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
