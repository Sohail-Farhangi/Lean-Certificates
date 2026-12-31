module

public import PCoeff.BeechOrdered

/-! # Choosing the secondary area threshold after the shift index -/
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
namespace Beech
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

open Bower

theorem choice (hg : Gauge T a K) (hδ : 0 < δ)
    (hB : 1 ≤ B₀) (hB' : 2/δ ≤ B₀) (hQ : wallRate T ≤ Q₀) :
    ∃ (N : ℕ) (A U : ℝ), k*B₀ ≤ N ∧ 0 < A ∧ threshold T N ≤ U ∧
      16*need N*Q₀ ≤ U ∧
      ∀ᶠ r in usual T, ChoiceAt T a δ B₀ Q₀ U A r.1 N r.2.1 r.2.2 := by
  obtain ⟨N,hn⟩ := exists_nat_gt
    (max (k*B₀) (max ((k*16:ℕ):ℝ) (Bell.reach T δ)))
  rw [max_lt_iff,max_lt_iff] at hn
  obtain ⟨h₁,h₂,h₃⟩ := hn
  have hk : k*16 < N := by exact_mod_cast h₂
  have h₄ : Bell.reach T δ ≤ 16*need N := by
    unfold need
    linarith only [h₃,Nat.cast_nonneg (α:=ℝ) N,sq_nonneg (N:ℝ)]
  let U := max (threshold T N) (max (wallRate T) (16*need N*Q₀))
  have hu : wallRate T ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have hv : 16*need N*Q₀ ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨A,E,R,h⟩ := terms hg.size T hB hQ h₁.le hu hv
  exact ⟨N,A,U,h₁.le,h.size,le_max_left _ _,hv,Bower.choose hg hδ hB' h hk h₄⟩

end Beech

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
