module

public import PCoeff.CapeHigh

/-! # Nonexceptional comparisons have low heights at arbitrarily chosen broad scales -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}


theorem calm (hc : Cruise T H x z f d R R' a K u) (hb : 2*R*(wallRate T*u) < 1)
    (hn : (widthMap H x,z) ∉ rare T (floorAt R') (fare R') u)
    (hl : breadth k K * d ≤ D) (ht : 1 ≤ R*(t*d)) :
    Calm T (widthMap H x) z D t := by
  intro q M y h hw
  refine ⟨hc.main.check.entrance.ahead h,?_⟩
  intro i hi
  by_contra! hh
  exact hn (hc.broad hb h hw (ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh.le hc.main.check.pos.le)
    (zero_le_one.trans hc.large))) (hl.trans hi.le))

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
