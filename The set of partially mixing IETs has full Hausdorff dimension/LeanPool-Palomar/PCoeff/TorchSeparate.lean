module

public import PCoeff.TorchOuter

/-! # Large exterior columns have widely separated scales -/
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
namespace Torch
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


theorem separate (hh : 0 < h₁) (ht : 0 < T₁)
    (hi : 2*E₀ < h₁*d) (hj : 2*E₀ < b₁*T₁)
    (hm : min h₁ T₁ * min b₁ d ≤ 2*E₀) :
    (d < b₁ ∧ T₁ < h₁ ∧ T₁*d ≤ 2*E₀) ∨
      (b₁ < d ∧ h₁ < T₁ ∧ h₁*b₁ ≤ 2*E₀) := by
  rcases le_total d b₁ with he|he
  · rw [min_eq_right he] at hm
    have ht' : T₁ < h₁ := by
      by_contra! hn
      rw [min_eq_left hn] at hm
      exact hi.not_ge hm
    rw [min_eq_right ht'.le] at hm
    exact .inl ⟨(mul_lt_mul_iff_right₀ ht).mp (hm.trans_lt (by rwa [mul_comm T₁ b₁])),
      ht',hm⟩
  rw [min_eq_left he] at hm
  have ht' : h₁ < T₁ := by
    by_contra! hn
    rw [min_eq_right hn,mul_comm] at hm
    exact hj.not_ge hm
  rw [min_eq_left ht'.le] at hm
  exact .inr ⟨(mul_lt_mul_iff_right₀ hh).mp (hm.trans_lt hi),ht',hm⟩

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
