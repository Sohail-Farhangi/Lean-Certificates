module

public import PCoeff.SwellBounds
public import PCoeff.RillApprox

/-! # Constants controlling both comparisons at bounded product -/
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
namespace Surf
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}


structure Terms (T : Shining π) (a K δ L b c : ℝ) (A N : ℕ) (Q C D R : ℝ) : Prop where
  gauge : Gauge T a K
  bound : 0 < L
  floor : 0 < δ
  width : Pier.breadth k K ≤ b
  twice : 2/δ ≤ b
  cost : Bank.costFactor k*c < (Speed.length T.L)⁻¹
  sched : Schedule k b L c A N
  count : (N:ℝ) ≤ Q
  other : ((N:ℝ)+1)*L ≤ Q*(c/2)
  fee : C = Q*(1+premium A N)
  pos : 0 < D
  deep : (N:ℝ)*(Q*(L+1)) ≤ Gulf.depth T * (D*T.eps)
  ready : Cape.ready A N c R
  high : b ≤ R*c
  initial : L ≤ R
  limit : Q*(L+1) ≤ R
  time : Q ≤ R*δ
  small : (N:ℝ) ≤ R*a
  large : b*(Q*(L+1)) ≤ R*(c*a)

namespace Terms
variable (h : Terms T a K δ L b c A₀ N₀ Q C₁ F₁' R)
include h

theorem many : 0 < N₀ := (Nat.zero_le _).trans_lt h.sched.count

theorem q_ge : 1 ≤ Q := (show (1:ℝ) ≤ N₀ by exact_mod_cast h.many).trans h.count

theorem rate : premium A₀ N₀ ≤ C₁ := by
  rw [h.fee]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by linarith only [premium_ge A₀ N₀]) h.q_ge)

theorem base : 1 ≤ C₁ := (premium_ge _ _).trans h.rate

theorem r_ge : 1 ≤ R := by
  have hl := h.ready.1
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hl

end Terms

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
