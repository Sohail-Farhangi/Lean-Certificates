module

public import PCoeff.HelmCollect
public import PCoeff.ShaleTrace

/-! # The thin terminal branch has zero leading coefficient -/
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


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


open Cliff
variable {D : Port T.row T.L T.R q}

theorem thin (hk : 4 ≤ k) (hs : Peak.Symmetric T) (hr : Solitary T.row)
    (hc : Charged T a R u) (hx : x ∈ slice T.R)
    (hf : Wins H u x z f) (hz : Chill T (widthMap H x) z f d R u)
    (ht : 0 ≤ height T.row z ⬝ᵥ f) (ht' : (height T.row z ⬝ᵥ f)*d ≤ R)
    (hd' : 2*d ≤ T.eps) (ha : 0 < a) (hδ : 5*d ≤ δ) (hδ' : 2*d ≤ a*δ)
    (hb : missed T.row (widthMap H x) f ≤ b)
    (h : RidgeAt T (widthMap H x) z f q D y e δ b)
    (hi : 1 ≤ R * (height q (undo D.start z) e.winner * d))
    (hq : q = orient e.side (A++[e.winner]) (B++e.winner::W))
    (hw : ThinTerminal q e.side e.winner W y (undo D.start z) d R E₀) :
    (widthMap H x,z) ∈ rare T (floorAt R) (costAt R) u := by
  have hh := hz.entrance.ahead D.left e.winner
  have hl := hb.trans_lt h.critical.openAt
  have hy : δ < y e.winner := sub_pos.mp (pos_of_mul_pos_right
    (measureReal_nonneg.trans_lt hl) hh.le)
  have hg := gap (D.left.valid T.standard.1) hq (D.left.width_iff.mp h.widths).1

  refine collect hk hs hr hc hx hz.entrance hf D.left h.widths (Cliff.terminal hq) h.unsigned
    hz.shift hz.pos hd' ht ht' (zero_lt_one.trans_le hz.large) hi ?_ ?_ ?_ ?_ ha ?_
  · exact hl.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left
      (by linarith only [hz.pos,hδ] : d ≤ δ) _) hh.le)
  · rw [hg]; exact hw.2.1
  · rw [hg]; exact hw.2.2.2.1
  · linarith only [hδ,hy,hz.pos]
  exact hδ'.trans (mul_le_mul_of_nonneg_left hy.le ha.le)

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
