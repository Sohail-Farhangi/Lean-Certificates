module

public import PCoeff.ShaleObstruction

/-! # Terminal tests at every critical threshold -/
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

def Trace (q : Rows (Fin k)) (e : Arrow (Fin k)) (y v : Space k) (d R b : ℝ) :=
  ∃ A B W, q = orient e.side (A++[e.winner]) (B++e.winner::W) ∧
    Terminal W e.loser ∧
      (ThinTerminal q e.side e.winner W y v d R b ∨ LowTerminal q e.winner W y v d R b)

theorem RidgeAt.trace (hp : RidgeAt T x z f q D y e δ b)
    (hc : Chill T x z f d R u) (hk : 4 ≤ k) (hr : Solitary T.row) (hu : 0 ≤ u)
    (hf : Above T.row x z f (1-u)) (ht : 0 ≤ height T.row z ⬝ᵥ f)
    (ht' : (height T.row z ⬝ᵥ f)*d ≤ R) (hδ : 5*d ≤ δ) (hδ' : 2*δ ≤ R*d)
    (hb : 0 ≤ b) (hb' : 2*b ≤ R*(wallRate T*u))
    (he : 2*R*(wallRate T*u) < 1) (he' : 2*R*(k*(R*R)*(wallRate T*u)) < 1)
    (he'' : R*((k+1)*(wallRate T*u)) < 1)
    (hi : 1 ≤ R * (height q (undo D.start z) e.winner * d)) :
    Trace q e y (undo D.start z) d R (wallRate T*u) := by

  obtain ⟨r,_,A,B,C,_,_,hq,_⟩ := hp.critical.step
  have hh := hp.window hc.entrance ht ht' hδ' hc.payment hb'
  have hl : δ < y e.winner := sub_pos.mp (pos_of_mul_pos_right (hb.trans_lt hp.critical.openAt)
    (hc.entrance.ahead D.left _).le)
  have hg := (mul_le_mul_of_nonneg_left hc.payment
    (show 0 ≤ (k:ℝ)+1 by positivity)).trans
    (le_of_mul_le_mul_left (he''.le.trans hi) (zero_lt_one.trans_le hc.large))
  exact ⟨A,B,C++[e.loser],hq,⟨C,rfl⟩,hc.obstruction hk hr hu hf D.left hp.widths hp.unsigned
    hh hq (by simp) hi hg (hδ.trans hl.le) he he'⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
