module

public import PCoeff.BendPair

/-! # Time cost of a common area carrier -/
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


theorem PairAt.duration (hp : PairAt r v z a b c o o)
    (ht : 0 ≤ t) (hf : (height r z o-t)*v o ≤ K) :
    max a b ≤ k*(t*c+K) := by
  have hc := mul_le_mul_of_nonneg_left (hp.2.2.1 rfl) ht
  have hh : v o*height r z o ≤ t*c+K := by linarith only [hc,hf]
  exact (max_le hp.1 hp.2.1).trans
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))

theorem PairAt.distinct (hp : PairAt r v z a b c o w)
    (ht : 0 ≤ t) (hf : ∀ m, (height r z m-t)*v m ≤ K)
    (hh : k*(t*c+K) < max a b) : o ≠ w := by
  rintro rfl
  exact hh.not_ge (hp.duration ht (hf _))

theorem PairAt.clip (hp : PairAt r v z a b c o w) (hr : r.Valid)
    (hv : ∀ i, 0 < v i) (he : Ends r o w) :
    min (v o) (v w) ≤ c := by
  obtain ⟨σ,A,B,hq⟩ := he
  cases σ
  · rw [min_comm,← Riding.Glen.terminal hr hv (i:=w) (j:=o)
      (by rw [hq]; exact ⟨B,rfl⟩) (by rw [hq]; exact ⟨A,rfl⟩)]
    exact hp.2.2.2.2
  rw [← Riding.Glen.terminal hr hv (i:=o) (j:=w)
    (by rw [hq]; exact ⟨A,rfl⟩) (by rw [hq]; exact ⟨B,rfl⟩)]
  exact hp.2.2.2.1

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
