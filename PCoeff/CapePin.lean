module

public import PCoeff.CapeMast

/-! # Application to a comparison pinned near the end of a return -/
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


theorem pinned (hc : Cruise T H x z f d R R' a K u) (hb : 2*R*(wallRate T*u) < 1)
    (hn : (widthMap H x,z) ∉ rare T (floorAt R') (fare R') u)
    (hl : breadth k K * d ≤ D) (ht : 1 ≤ R*(t*d)) (hd : 0 < D) (ht' : 1 ≤ t)
    (hp : Pin H x z f δ) (hD : 2*(d/δ) ≤ D)
    (ha : Bank.costFactor k * D * t + k*(2*(wallRate T*u)) < (Speed.length T.L)⁻¹) :
    Mast T (widthMap H x) z D t := by
  have he := hc.main.check.entrance
  have hh := hc.main.check.payment
  have h₀ := measureReal_nonneg.trans hh
  obtain ⟨q,M,N,y,_,_,h,_,hw,_,_,hg,_,_⟩ := hp
  refine mast he hc.main.solitary (calm hc hb hn hl ht) hd ht'
    (mul_nonneg zero_le_two h₀) h hw (fun m ↦ ?_) ha
  rw [hc.main.check.shift] at hD
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hD _) (he.ahead h m).le).trans
    ((hg m).trans (mul_le_mul_of_nonneg_left hh zero_le_two))

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
