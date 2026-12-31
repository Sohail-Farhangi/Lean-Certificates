module

public import PCoeff.BendPortion

/-! # A descendant carrying a definite share of the original area -/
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


theorem share (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : ∀ i, 0 < height p z i) (ha : 0 ≤ a) (hi : k*a < x i*height p z i) :
    ∃ j, i ∈ itinerary l j ∧ a < y j*height q (undo l z) j := by
  have hh := h.width_iff.mp hw
  by_contra! hc
  have hs : ∑ j, product ℝ l i j * y j * height p z i ≤ ∑ _ : Fin k, a := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hm : i ∈ itinerary l j
    · have h₀ := mul_le_mul_of_nonneg_left (portion h hp hz i j) (hh.1 j).le
      linarith only [h₀,hc j hm]
    rw [mult,Cairn.absent hm,zero_mul,zero_mul]
    exact ha
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [hh.2] at hi
  exact hi.not_ge hs

theorem largest (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : ∀ i, 0 < height p z i) (i : Fin k) :
    ∃ j, i ∈ itinerary l j ∧ x i*height p z i ≤ k*(y j*height q (undo l z) j) := by
  let S := Finset.univ.filter fun j ↦ i ∈ itinerary l j
  have h₀ : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,self _ _⟩
  obtain ⟨m,hm,hh⟩ := Finset.exists_max_image S (fun j ↦ y j*height q (undo l z) j) ⟨i,h₀⟩
  refine ⟨m,(Finset.mem_filter.mp hm).2,le_of_not_gt ?_⟩
  have ht : 0 ≤ height q (undo l z) m := by
    rw [← Traverse.cost_label h hp]
    exact Edge.cost_nn hz _
  intro hi
  obtain ⟨j,hj,hj'⟩ := share h hp hw hz (mul_nonneg ((h.width_iff.mp hw).1 _).le ht) hi
  exact hj'.not_ge (hh j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
