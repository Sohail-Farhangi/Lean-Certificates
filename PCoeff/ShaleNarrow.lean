module

public import PCoeff.ShaleWindow
public import PCoeff.ShaleObtain

/-! # The losing width or the excess is small at a cold critical cut -/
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


variable {D : Port T.row T.L T.R q}

theorem narrow (hs : Step q e r) (hw : d ≤ y e.winner)
    (hi : 1 ≤ R * (height q v e.winner * d))
    (hc : ∀ i j, ¬ Hot q y v i j d R) :
    y e.loser < d ∨ (y e.winner - y e.loser < d ∧ R * (height q v e.loser * d) < 1) := by
  refine or_iff_not_imp_left.mpr fun hn ↦ ?_
  have hl := le_of_not_gt hn
  obtain ⟨hne,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := terminals hs
  · have hh : ¬ (d + y e.loser ≤ y e.winner ∨ 1 ≤ R * (height q v e.loser * d)) :=
      fun h ↦ hc _ _ ⟨h₁,h₂,hne,hw,hl,.inl ⟨hi,h⟩⟩
    exact ⟨sub_lt_iff_lt_add.mpr (not_le.mp fun h ↦ hh (.inl h)),
      not_le.mp fun h ↦ hh (.inr h)⟩
  exact ⟨sub_lt_iff_lt_add.mpr (not_le.mp fun h ↦
    hc _ _ ⟨h₁,h₂,hne.symm,hl,hw,.inr ⟨hi,h⟩⟩),not_le.mp fun h ↦
    hc _ _ ⟨h₁,h₂,hne.symm,hl,hw,.inl ⟨h,.inr hi⟩⟩⟩

theorem RidgeAt.cold (hp : RidgeAt T x z f q D y e δ b)
    (he : Entrance T x z) (hc : Cold T x z f R u)
    (hd : d = |T.row.jump x ⬝ᵥ f|) (hδ : d ≤ δ) (hb : 0 ≤ b)
    (hw : WindowCost q y (undo D.start z) d t R (wallRate T*u))
    (hi : 1 ≤ R * (height q (undo D.start z) e.winner * d)) :
    y e.loser < d ∨ (y e.winner - y e.loser < d ∧
     R * (height q (undo D.start z) e.loser * d) < 1) := by
  subst d
  obtain ⟨r,hs⟩ := hp.critical.step
  refine narrow hs (hδ.trans ?_) hi (hc _ D hp.tile y hp.widths t hw)
  exact (sub_pos.mp (pos_of_mul_pos_right (hb.trans_lt hp.critical.openAt)
    (he.ahead D.left _).le)).le

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
