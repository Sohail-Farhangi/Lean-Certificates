module

public import PCoeff.CairnColumn

/-! # Equal absolute jumps determine the whole positive period -/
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


theorem read_time (hp : p.Valid) (hx : Independent x)
    (hf : Grid f) (hv : Grid v)
    (he : |p.jump x ⬝ᵥ f| = |p.jump x ⬝ᵥ v|)
    (ht : 0 < height p z ⬝ᵥ f) (hu : 0 < height p z ⬝ᵥ v) :
    height p z ⬝ᵥ f = height p z ⬝ᵥ v := by
  have h (w : Space k) (hw : Grid w)
      (ha : p.jump x ⬝ᵥ f = p.jump x ⬝ᵥ w) :
      height p z ⬝ᵥ f = height p z ⬝ᵥ w := by
    apply Edge.roof_eq hp
    change row p (f-w) = 0
    rw [map_sub,sub_eq_zero]
    change height p f = height p w
    apply Riding.read_grid hx (grid_height _ hf) (grid_height _ hw)
    rwa [dotProduct_comm x,dotProduct_comm x,← Arc.dual hp,← Arc.dual hp]
  rcases abs_eq_abs.mp he with hh|hh
  · exact h v hv hh
  have h₀ : Grid (0 : Space k) := ⟨0,by ext; simp [integerRow]⟩
  have ht' := h (-v) (by simpa using h₀.sub hv) (by rwa [dotProduct_neg])
  rw [dotProduct_neg] at ht'
  linarith only [ht',ht,hu]

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
