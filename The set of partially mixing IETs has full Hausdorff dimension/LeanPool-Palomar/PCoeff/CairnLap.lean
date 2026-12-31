module

public import PCoeff.CairnAll
public import PCoeff.DeckLaps
public import PCoeff.DeckRise

/-! # Identification of the labels crossed during a rotation -/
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
namespace Cairn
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
theorem atom' (i : Fin k) : Order.atom i = (Pi.single i 1 : Space k) := by
  ext j
  simp [Order.atom,Pi.single_apply]

theorem absent (hv : i ∉ U) : vector U i = 0 := by
  rw [vector,PMix.Rauzy.visits,List.map_congr_left (g:=fun _ ↦ (0:ℤ))
    (fun a ha ↦ ite_eq_right (show a ≠ i by rintro rfl; contradiction))]
  simp

theorem touched (hg : growsAt p i W 1 J) (hn : W.Nodup) (hm : j ∈ W) :
    i ∈ itinerary J j := by
  have ho : spanLen W (Pi.single j 1 : Space k) = 1 := by
    rw [spanLen,← List.sum_toFinset _ hn]
    simp [Pi.single_apply,hm]
  have he := congrFun (transported J j) i
  rw [vector_one,hg.2,ho,atom',Nat.cast_one,one_mul,one_smul,Pi.add_apply,Pi.single_eq_same] at he
  by_contra hv
  rw [absent hv] at he
  by_cases h : i = j <;> simp [h] at he; linarith

theorem untouched (hp : p.Valid) (hg : growsAt p i W 1 J) (hm : j ∉ W) :
    height p (undo J z) j = height p z j := by
  have ho : spanLen W (Pi.single j 1 : Space k) = 0 :=
    (Ink.blank fun n hn ↦ by
      simp [show n ≠ j by rintro rfl; contradiction]).1
  rw [← vertical hg.1 hp,pole,hg.2,ho,mul_zero,zero_smul,add_zero,dotProduct_single,mul_one]

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
