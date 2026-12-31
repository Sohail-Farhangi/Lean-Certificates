module

public import PCoeff.WakeFit

/-! # Picking the sampling frequency before the horizontal test count -/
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


open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ : ℝ}

structure Schedule (k : ℕ) (B L c : ℝ) (A N : ℕ) : Prop where
  positive : 0 < c
  broad : 1 ≤ B
  many : 3 ≤ A
  fast : 10*(k*B)*L < A*c
  jump : k*B ≤ N
  count : k*(3*A+1) < N

def ready (A N : ℕ) (c R : ℝ) :=
  (N:ℝ)+1 ≤ R ∧ 2*(A:ℝ)*need N ≤ R*c

theorem choose_schedule (k : ℕ) (hB : 1 ≤ b₁) (L : ℝ) (hc : 0 < c₁) :
    ∃ A N : ℕ, Schedule k b₁ L c₁ A N := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 3 (10*(k*b₁)*L/c₁))
  obtain ⟨N,hN⟩ := exists_nat_gt (max (k*b₁) ((k*(3*A+1):ℕ):ℝ))
  have h₁ : (3:ℝ) < A := (le_max_left _ _).trans_lt hA
  have h₂ : ((k*(3*A+1):ℕ):ℝ) < N := (le_max_right _ _).trans_lt hN
  exact ⟨A,N,hc,hB,by exact_mod_cast h₁.le,(div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hA),
    (le_max_left _ _).trans hN.le,by exact_mod_cast h₂⟩

theorem eventually_ready (A N : ℕ) (hc : 0 < c₁) :
    ∀ᶠ R : ℝ in atTop, ready A N c₁ R := by
  filter_upwards [eventually_ge_atTop ((N:ℝ)+1),
    eventually_ge_atTop (2*(A:ℝ)*need N/c₁)] with R h h'
  exact ⟨h,(div_le_iff₀ hc).mp h'⟩

theorem need_pos (n : ℕ) : 0 < need n := by unfold need; positivity

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
