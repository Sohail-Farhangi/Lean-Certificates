module

public import PCoeff.BendDuration

/-! # Price of a connecting band times the smaller area -/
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
namespace Bend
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


def limit (n : ℕ) : ℝ := 64*↑(n*n:ℕ)*n

theorem level (hK : K ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u)
    (ha : 0 < a) (hg : |g| ≤ N₀*d) (hb' : b ≤ a) :
    Riding.Glen.levy K N₀ u g a * b ≤ limit N₀ * u * d/2 := by
  have hn := hK.1
  refine le_trans (mul_le_mul_of_nonneg_left hb' (show 0 ≤ Riding.Glen.levy K N₀ u g a by
    unfold Riding.Glen.levy; positivity)) ?_
  rw [Riding.Glen.levy,div_mul_cancel₀ _ ha.ne']
  calc
    _ ≤ 32*K*↑(N₀*N₀:ℕ)*u*(N₀*d) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ 32*1*↑(N₀*N₀:ℕ)*u*(N₀*d) := by
      have hd := (abs_nonneg g).trans hg
      gcongr; exact hK.2
    _ = _ := by unfold limit; ring

theorem joint {g' : ℝ} (hK : K ∈ Icc (0:ℝ) 1) (hu : 0 ≤ u) (ha : 0 < a) (hb : 0 < b)
    (hg : |g| ≤ N₀*d) (hg' : |g'| ≤ N₀*d) :
    (Riding.Glen.levy K N₀ u g a + Riding.Glen.levy K N₀ u g' b)*min a b ≤
      limit N₀ * u * d := by
  rw [add_mul]
  exact (add_le_add (level hK hu ha hg (min_le_left ..))
    (level hK hu hb hg' (min_le_right ..))).trans_eq (add_halves _)

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
