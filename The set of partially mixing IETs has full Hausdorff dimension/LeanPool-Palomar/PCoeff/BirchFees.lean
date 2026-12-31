module

public import PCoeff.BendCensus
public import PCoeff.AltoInitial

/-! # At least one traversal lasts at most a constant times the error times the test duration -/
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
namespace Birch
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


def tariff (N : ℕ) := (2560:ℝ)*↑(N*N:ℕ)

theorem fees {g' : ℝ} (hK : 0 < K) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b)
    (hh : K ≤ 40*t*(Riding.Glen.levy K N₀ u g a + Riding.Glen.levy K N₀ u g' b)) :
    a ≤ tariff N₀*u*t*|g| ∨ b ≤ tariff N₀*u*t*|g'| := by
  rw [mul_add] at hh
  have h₀ {a g : ℝ} (ha : 0 < a) (he : K ≤ 80*t*Riding.Glen.levy K N₀ u g a) :
      a ≤ tariff N₀*u*t*|g| := by
    rw [Riding.Glen.levy,← mul_div_assoc,le_div_iff₀ ha] at he
    apply le_of_mul_le_mul_left _ hK
    exact he.trans_eq (by unfold tariff; ring)
  rcases le_total (Riding.Glen.levy K N₀ u g a) (Riding.Glen.levy K N₀ u g' b) with h|h
  · exact .inr (h₀ hb (by linarith only [hh,mul_le_mul_of_nonneg_left h ht.le]))
  exact .inl (h₀ ha (by linarith only [hh,mul_le_mul_of_nonneg_left h ht.le]))

end Birch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
