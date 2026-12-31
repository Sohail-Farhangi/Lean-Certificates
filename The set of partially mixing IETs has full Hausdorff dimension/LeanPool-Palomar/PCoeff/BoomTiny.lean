module

public import PCoeff.BoomLaunch

/-! # Small horizontal drift at any broad column pays for an exceptional visit -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

namespace Launch
variable (hc : Launch T H x z f d R a K u)
include hc


theorem tiny (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : K*d ≤ y i)
    (hg : |q.jump y i| < 2*d) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u := by
  have he := hc.check.entrance
  have h₀ := hc.check.pos
  have h₁ := hc.wide
  have h₂ : 0 < a := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<2)
    hc.small) (by linarith only [h₁])
  have h₃ : 2*d ≤ a*y i :=
    (mul_le_mul_of_nonneg_right hc.small h₀.le).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl h₂.le)
  refine Helm.broad hc.size hc.symmetry hc.solitary hc.ready hc.exit he hc.rate hc.win h hw
    hc.check.shift h₀ hc.margin hc.time hc.cap hc.check.large hi (hc.ample h hi hl) ?_ ?_
  · linarith only [hg,h₀,hl,mul_le_mul_of_nonneg_right h₁ h₀.le]
  refine (mul_lt_mul_of_pos_right (hg.trans_le h₃) (he.ahead h i)).trans_le ?_
  rw [mul_assoc,mul_comm (y i)]
  exact mul_le_of_le_one_right h₂.le (after_tower T.cut T.standard h he.tall i he.wide hw)

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
