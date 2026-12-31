module

public import PCoeff.BirchConflict

/-! # Refining the alternatives at first excessive height -/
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


def Contest (T : Shining π) (X z : Space k) (d u a B Q U A τ : ℝ) (N : ℕ)
    (E : List (Arrow (Fin k))) :=
  Breach (B*d) (Q*u/d) T.row E X z ∨
    (Guard (B*d) (Q*u/d) T.row E X z ∧ ∃ i j, i ≠ j ∧
      Bower.Sweep T X z d a u N E (B*d) (Q*u/d) A i ∧
      Bower.Sweep T X z d a u N E (B*d) (Q*u/d) (U*u) j ∧
      (Swift T X z d a u N E (B*d) (Q*u/d) A τ i ∨
      Swift T X z d a u N E (B*d) (Q*u/d) (U*u) τ j))

theorem contest (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (hu : u ∈ Icc (0:ℝ) (1/20)) (ht : 0 < height T.row z ⬝ᵥ f)
    (hp : Pin H x z f δ)
    (hB : 0 ≤ B₀) (hB' : 2/δ ≤ B₀)
    (hb : cutoff T ≤ U₀) (hc : U₀*u ≤ A₂)
    (h : Bower.Fork T (widthMap H x) z d u a B₀ Q₀ U₀ A₂ N₀ E) :
    Contest T (widthMap H x) z d u a B₀ Q₀ U₀ A₂ (height T.row z ⬝ᵥ f) N₀ E := by
  rcases h with h|⟨hg,i,j,hn,hi,hj⟩
  · exact Or.inl h
  have hD' : 2*(d/δ) ≤ B₀*d := by
    rw [show 2*(d/δ) = 2/δ*d by ring]
    exact mul_le_mul_of_nonneg_right hB' hd.le
  have h₀ := mul_le_mul_of_nonneg_right hb hu.1
  exact .inr ⟨hg,i,j,hn,hi,hj,conflict hr he hf hs hd hd' hk hu ht hp
    (mul_nonneg hB hd.le) hD' (h₀.trans hc) h₀ hn hi hj⟩

end Birch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
