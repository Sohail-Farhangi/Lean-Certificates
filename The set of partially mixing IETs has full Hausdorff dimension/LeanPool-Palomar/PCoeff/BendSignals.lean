module

public import PCoeff.BendWord
public import PCoeff.GlenTransition

/-! # Reverse signals along reflected paths -/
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


def Back (l : List (Arrow (Fin k))) (i j : Fin k) (U : List (Fin k)) :=
  ∃ B C, U = B++C ∧ j ∈ B ∧ i ∈ unfoldPath l C

theorem reverse (h : Back l i j (itinerary N o)) :
    Switch (l.map Mirror.change) i j (itinerary (N.map Mirror.change) o) := by
  obtain ⟨B,C,h₁,h₂,h₃⟩ := h
  rw [word,h₁,List.reverse_append]
  refine ⟨_,_,rfl,?_,?_⟩
  · rwa [unfold_word,List.mem_reverse]
  rwa [List.mem_reverse]

theorem cross (hp : p.Valid) (hx : ∀ i, 0 < x i) (i j : Fin k) :
    volume.real (Traverse.cross (Shape.turn p) x j i) = volume.real (Traverse.cross p x i j) := by
  rw [Traverse.cross_volume (valid_turn hp) hx,Traverse.cross_volume hp hx,Set.inter_comm]
  rfl

theorem both (h₁ : i ∈ unfoldPath l U) (h₂ : j ∈ U) (hi : i ∉ itinerary l j) :
    Switch l i j U ∨ Back l i j U := by
  obtain ⟨B,C,rfl⟩ := List.append_of_mem h₂
  rw [unfoldPath,List.flatMap_append,List.flatMap_cons] at h₁
  rcases List.mem_append.mp h₁ with h|h
  · exact Or.inl ⟨_,_,rfl,h,List.mem_cons_self⟩
  exact Or.inr ⟨B++[j],C,by rw [List.append_assoc]; rfl,by simp,
    (List.mem_append.mp h).resolve_left hi⟩

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
