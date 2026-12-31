module

public import PCoeff.RowanCosts

/-! # A ladder that detects long runs around a short gap -/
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
namespace Pine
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

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}


def bound (T : Shining π) (δ a : ℝ) :=
  max (4*a+1) (max ((k*16:ℕ):ℝ) (Bell.reach T δ))

def turns (T : Shining π) (δ a : ℝ) : ℕ :=
  Classical.choose (exists_nat_gt (bound T δ a))

theorem turn_bounds (T : Shining π) (δ a : ℝ) :
    let N := turns T δ a
    4*a+1 ≤ N ∧ k*16 < N ∧ Bell.reach T δ ≤ 16*need N := by
  let N := turns T δ a
  have hn : bound T δ a < N := Classical.choose_spec (exists_nat_gt _)
  rw [bound,max_lt_iff,max_lt_iff] at hn
  obtain ⟨h₁,h₂,h₃⟩ := hn
  refine ⟨h₁.le,by exact_mod_cast h₂,?_⟩
  change Bell.reach T δ ≤ 16*need N
  unfold need
  linarith only [h₃,Nat.cast_nonneg (α:=ℝ) N,sq_nonneg (N:ℝ)]

def charge (k : ℕ) (a b L : ℝ) (N : ℕ) :=
  max L (max (16*need N) (max (((N:ℝ)+1)/a) (max (Poplar.fare k N) (Poplar.toll k N b))))

def bar (T : Shining π) (δ a b L v : ℝ) := charge k a b L (turns T δ v)

theorem bar_bounds (T : Shining π) (δ a b L : ℝ) (n : ℕ) :
    let w := Rowan.steps (bar T δ a b L)
    let N := turns T δ (Elm.prior w n)
    L ≤ w n ∧ 16*need N ≤ w n ∧ ((N:ℝ)+1)/a ≤ w n ∧ Poplar.fare k N ≤ w n ∧
      Poplar.toll k N b ≤ w n := by
  have h := Rowan.rule (bar T δ a b L) n
  simp only [bar,charge,max_le_iff] at h
  exact h

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
