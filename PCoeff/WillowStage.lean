module

public import PCoeff.JuniperConfine

/-! # A finite budget for changes of winning row -/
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
namespace Willow
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

def broad (D : ℝ) (x : Space k) := Finset.univ.filter fun i ↦ D < x i
def low (t : ℝ) (v : Space k) := Finset.univ.filter fun i ↦ v i ≤ t

def ready (σ : Side) (D t : ℝ) (x v : Space k) (l : List (Arrow (Fin k))) :=
  ∀ e J, l = e::J → D < x e.loser ∧ (e.side = σ → v e.loser ≤ t)

def count (D t : ℝ) (x v : Space k) := (broad D x).card + (low t v).card

def stage (σ : Side) (D t : ℝ) (x v : Space k) (l : List (Arrow (Fin k))) :=
  2 * count D t x v + if ready σ D t x v l then 0 else 1

theorem ceiling (σ : Side) (D t : ℝ) (x v : Space k) (l : List (Arrow (Fin k))) :
    stage σ D t x v l ≤ 4*k+1 := by
  have h₁ : (broad D x).card ≤ k := by simpa using (broad D x).card_le_univ
  have h₂ : (low t v).card ≤ k := by simpa using (low t v).card_le_univ
  unfold stage count
  split <;> omega

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
