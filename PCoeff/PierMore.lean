module

public import PCoeff.PierWinning

/-! # Every sufficiently broad active label forces a later qualifying position -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


def baseWidth (k : ℕ) (K : ℝ) := K + 3*(2*(k:ℝ)+1) + 12
def breadth (k : ℕ) (K : ℝ) := 4^(12*k+3) * baseWidth k K

theorem baseWidth_pos (h : 5 ≤ K) (k : ℕ) : 0 < baseWidth k K := by
  unfold baseWidth
  have : 0 < K := by linarith
  positivity

namespace Cruise
variable (c₀ : Cruise T H x z f d R R' a K u)
include c₀

theorem more (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (hl : Pier.bill q y (height q (undo M z)) i d R (baseWidth k K) ≤ y i) :
    M.length < (spell H).length ∧
      ((widthMap H x,z) ∈ rare T (floorAt R') (fare R') u ∨
        Goes q y (undo M z) i d R (baseWidth k K)) := by
  have he := c₀.main
  have hx := he.check.entrance
  have hp := he.check.pos
  have hz := (baseWidth_pos he.wide k).le
  have hu : baseWidth k K * d ≤ y i := (le_mul_of_one_le_left
    (mul_nonneg hz hp.le) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans hl
  have h₁ : (K+3*(2*(k:ℝ)+1))*d ≤ y i :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤12)) hp.le).trans hu
  have h₂ : K*d ≤ y i :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le).trans h₁
  have h₃ : 12*d ≤ y i := by
    unfold baseWidth at hu
    linarith only [hu,hp,mul_le_mul_of_nonneg_right he.wide hp.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp.le]
  have hi' : 1 ≤ R'*(height q (undo M z) i*d) :=
    le_trans hi (mul_le_mul_of_nonneg_right c₀.bigger (mul_nonneg (hx.ahead h _).le hp.le))
  obtain ⟨hh,e,r,Y,hs,hY⟩ := he.needs h hw hi' h₂
  refine ⟨hh,?_⟩
  rcases eq_or_ne i e.winner with heq|hne
  · subst i
    exact (c₀.winning hb h hw hi h₃ h₁ hs.ends hs.1 hY.2.1).imp_right
      fun h₀ ↦ h₀.goes hp.le hz hl
  exact .inr (Pier.other hs hY (h.valid T.standard.1) (undo_cone h T.standard.1
    (source_base T.cut T.standard hx.tall).1) hne hp.le (zero_le_one.trans c₀.large) hz hi hl)

end Cruise

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
