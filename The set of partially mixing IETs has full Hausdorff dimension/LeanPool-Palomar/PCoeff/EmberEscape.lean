module

public import PCoeff.EmberAmple
public import PCoeff.EmberOnce

/-! # A lower bound on the displacement in exit coordinates -/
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


theorem escape (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hu : 0 ≤ u) (hc : wallRate T*u < minimum T)
    (hf : Above T.row (widthMap H x) z f (1-u))
    (hh : ∀ j, height T.row z ⬝ᵥ f < 2*height T.row (undo (spell H) z) j) :
    T.eps/2 < |T.row.jump (widthMap H x) ⬝ᵥ f| * den H x := by
  by_contra! hs
  have hz := source_base T.cut T.standard he.tall
  have hm := ((le_add_of_nonneg_left (abs_nonneg _)).trans (rate_bound he hu hf rfl)).trans_lt hc
  have hq := T.cut.loop H
  have ha (i : Fin k) (v : Space k) :=
    once hq T.standard.1 (unscaled T.cut hx H) (slice_normal T.cut he.wide)
      (fun j ↦ (height_le hz.1 j).trans_eq hz.2) (he.ahead hq)
      (hm.trans_le (ample ht hx he.tall hs i)) hh v
  obtain ⟨i,j,_,_,hne,_⟩ := T.standard.2
  exact hne (hr _ (reach_self _) _ _ (fun v ↦ (ha i v).trans (ha j v).symm))

end Ember

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
