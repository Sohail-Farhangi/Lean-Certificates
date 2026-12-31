module

public import PCoeff.SparkQuantized

/-! # The one-step obstruction for comparisons up to twice the shortest return -/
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
namespace Ember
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


theorem once (h : Walk p M q) (hp : p.Valid) (hw : Widths M x y)
    (hx : Normalized x) (hc : ∀ j, height p z j ≤ 1)
    (ht : ∀ j, 0 < height q (undo M z) j)
    (hl : volumeLoss p x f s < height q (undo M z) i * (y i - |s|))
    (hh : ∀ j, height p z ⬝ᵥ f < 2*height q (undo M z) j) (v : Space k) :
    height q v i = height q v ⬝ᵥ undo M f := by
  obtain ⟨a,b,ha,_,U,hU,hf,hv⟩ := Flint.wide h hp hw hx hc (ht i).le hl
  have hq := h.valid hp
  obtain ⟨j,U,rfl⟩ := List.exists_cons_of_ne_nil hU
  rw [follows] at hf
  obtain rfl := piece_unique (h.width_iff.mp hw).1 ha hf.1 (hq.2.2 i).1 (hq.2.2 j).1
  have he := transport_area h hp (undo M f) z
  rw [cancel h,← roof_eq hq hv] at he
  cases U with
  | nil => rw [← roof_eq hq hv]; exact (cost_one _ _).symm
  | cons o U =>
    change _ = Edge.cost _ _ at he
    rw [show i::o::U = [i]++([o]++U) from rfl,Edge.cost_add,Edge.cost_add,cost_one,cost_one] at he
    linarith only [he,hh i,hh o,cost_nn ht U]

end Ember

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
