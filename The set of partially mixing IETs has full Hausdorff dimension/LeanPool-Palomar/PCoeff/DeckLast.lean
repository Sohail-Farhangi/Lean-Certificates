module

public import PCoeff.DeckSign

/-! # The last complete lap permitting a comparison -/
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

namespace Deck
open RankBand Tide

open Harbor Flint
variable {n₀ : ℕ} {F₁ : ℝ}


theorem final_lap (ha : 0 < a) (hg : 0 < g) (h0 : 0 ≤ F₁) (hop : F₁ < a*(b-d)) :
    ∃ n₀ : ℕ, F₁ < a*(b-n₀*g-d) ∧ a*(b-((n₀:ℝ)+1)*g-d) ≤ F₁ := by
  have hx : ∃ n₀ : ℕ, a*(b-n₀*g-d) ≤ F₁ := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-d)/g)
    exact ⟨n,(mul_nonpos_of_nonneg_of_nonpos ha.le (by linarith [(div_lt_iff₀ hg).mp hn])).trans h0⟩
  have hne : Nat.find hx ≠ 0 := by
    intro he
    have hh := Nat.find_spec hx
    rw [he] at hh
    simp at hh
    exact hop.not_ge hh
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨n,lt_of_not_ge (Nat.find_min hx (by omega : n < Nat.find hx)),?_⟩
  have hh := Nat.find_spec hx
  rwa [hn,Nat.cast_succ] at hh

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
