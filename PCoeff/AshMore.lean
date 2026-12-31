module

public import PCoeff.AshWinning

/-! # The initial height test forces a terminal with room for a lap -/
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
namespace Ash
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier


def Opening (T : Shining π) (H : Block T.row T.L T.R 1) (x z : Space k)
    (d R K : ℝ) (M : List (Arrow (Fin k))) :=
  ∃ q N y i j, M <+: N ∧ N <+: spell H ∧ Walk T.row N q ∧ Widths N (widthMap H x) y ∧
    Ends q i j ∧ i ≠ j ∧ Pier.lit (height q (undo N z)) i d R ∧ K*d ≤ y i ∧
    |q.jump y i| + 4*d ≤ y i

namespace Survey
variable (c₀ : Survey T H x z f d R u)
include c₀

theorem more (hK : 12 ≤ K)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (hl : Pier.bill q y (height q (undo M z)) i d R K ≤ y i) :
    M.length < (spell H).length ∧
      (Opening T H x z d R K M ∨ Goes q y (undo M z) i d R K) := by
  have hp := c₀.pos
  have hz : 0 ≤ K := by linarith only [hK]
  have hu : K*d ≤ y i := (le_mul_of_one_le_left
    (mul_nonneg hz hp.le) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans hl
  have h₁ := (mul_le_mul_of_nonneg_right hK hp.le).trans hu
  obtain ⟨hM,hh,e,r,Y,hs,hY⟩ := c₀.needs h hw hi (by linarith only [hp,h₁])
  refine ⟨hh,?_⟩
  rcases eq_or_ne i e.winner with heq|hne
  · subst i
    rcases c₀.winning c₀.budget h hw hi h₁ hs.ends hs.1 hY.2.1 with hg|hg
    · exact .inl ⟨q,M,y,_,_,List.prefix_refl _,hM,h,hw,hs.ends,hs.1,hi,hu,hg⟩
    exact .inr (hg.goes hp.le hz hl)
  exact .inr (Pier.other hs hY (h.valid T.standard.1) (undo_cone h T.standard.1
    (source_base T.cut T.standard c₀.entrance.tall).1) hne hp.le c₀.large hz hi hl)

end Survey

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
