module

public import PCoeff.ShaleDue
public import PCoeff.ShaleDisperse

/-! # On an unsigned comparison the losing prefix of a broad terminal is small -/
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


open Gate.Deck

theorem cheap_prefix (hc : Chill T x z f d R u) (hk : 4 ≤ k) (hr : Solitary T.row)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y) (hn : ¬ Signed q (undo l f))
    (hh : WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u))
    (hq : q = orient σ (A++[i]) (B++i::W)) (hne : W ≠ [])
    (hi : 1 ≤ R * (height q (undo l z) i * d))
    (hb : (k+1)*missed T.row x f ≤ height q (undo l z) i * d)
    (hl : 5*d ≤ y i) (hW : spanLen W y ≤ 2*d) (hW' : ∀ m ∈ W, y m ≤ d) :
    wing σ q (undo l z) i * d ≤ k*(R*R)*(wallRate T*u) := by
  obtain ⟨_,j,hj,hj'⟩ := companion hc h hw hn hh hq hne hi hb hl hW
  have h₁ := due hk hr hc.entrance hu hf h hw hc.shift hc.pos (C:=[]) hq
    (by linarith only [hW,hc.pos,hl]) hj
  rw [min_eq_left (hW' _ hj)] at h₁
  have hz := undo_cone h T.standard.1 (source_base T.cut T.standard hc.entrance.tall).1
  linarith only [mul_le_mul_of_nonneg_left hj' (wing_nn hz σ i),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (Nat.cast_nonneg k) (mul_self_nonneg R))]

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
