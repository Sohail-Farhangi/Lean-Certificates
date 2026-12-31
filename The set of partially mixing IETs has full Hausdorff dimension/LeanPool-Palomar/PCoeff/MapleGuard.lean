module

public import PCoeff.MapleBound

/-! # The guard from flag and run estimates -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

theorem Screen.guard (S₀ : Screen σ D t A₀ p l x z) (hp : p.Valid)
    (hz : z ∈ cone p) (hv : ∀ m, 0 < height p z m)
    (hk : ∀ m, height p z m ≤ 1) (ha : 0 ≤ A₀) (hu : 1 ≤ t) :
    Bank.Trove.Guard D (capK k A₀*t) p l x z := by
  intro q M y hp' h hw
  have hi : wing σ p z ≤ height p z := by
    intro i
    rw [Cliff.parts σ p]
    exact le_add_of_nonneg_right (wing_nn hz _ _)
  exact ⟨fun m ↦ (hv m).trans_le (height_mono h hp hz m),
    (S₀.prefix hp').bound h hp hw hz hv ha (zero_le_one.trans hu)
      (Willow.initial ha hu hv hi hk) le_rfl⟩

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
