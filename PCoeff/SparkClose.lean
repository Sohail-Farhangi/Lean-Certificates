module

public import PCoeff.SparkFinance

/-! # The nearest positive multiple and its signed comparison -/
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
namespace Spark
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

open Riding.Ports
variable {ε : ℝ}


theorem close (hg : 0 < g) (hd : g/2 ≤ d) (hl : d ≤ K*g) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ K+1 ∧ |d-n*g| ≤ g/2 := by
  let n := ⌊d/g+1/2⌋₊
  have hp : 1 ≤ d/g+1/2 := by
    have : 1/2 ≤ d/g := (le_div_iff₀ hg).mpr (by linarith only [hd])
    linarith
  have h₁ : 1 ≤ n := Nat.le_floor (by push_cast; exact hp)
  have h₂ := Nat.floor_le (zero_le_one.trans hp)
  change (n:ℝ) ≤ _ at h₂
  have h₃ : d/g+1/2 < n+1 := Nat.lt_floor_add_one _
  refine ⟨n,h₁,by linarith only [h₂,(div_le_iff₀ hg).mpr hl],?_⟩
  rw [abs_le]
  have ha := mul_le_mul_of_nonneg_right h₂ hg.le
  have hb := mul_lt_mul_of_pos_right h₃ hg
  rw [add_mul,div_mul_cancel₀ _ hg.ne'] at ha hb
  constructor <;> linarith only [ha,hb]

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
