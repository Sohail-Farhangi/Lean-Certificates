module

public import PCoeff.SwellBounds
public import PCoeff.GulfAdmit
public import PCoeff.GulfShort

/-! # Small products admit a unique displacement for an indivisible comparison -/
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
namespace Swell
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


theorem relax (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hu : u ≤ b) : Wins H b x z f := by
  have ha := T.small.trans_le (T.toChanneled.bounds he.wide he.tall).2.2.1
  exact ⟨hf.1,hf.2.1,(mul_le_mul_of_nonneg_right (sub_le_sub_left hu 1) ha.le).trans hf.2.2⟩

theorem Safe.single (h : Safe T a D u (widthMap H x) z) (hg : Gauge T a K)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : Helm.Solid T.row f)
    (hj : g = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hl : g * (height T.row z ⬝ᵥ f) < a) :
    Encounter T H x z g u := by
  rw [hj] at hl ⊢
  obtain ⟨_,hc,_,hh⟩ := Gulf.admit hg.size hg.symmetry hg.solitary h.low hx he hf rfl rfl hl
  rwa [hh hs] at hc

theorem Safe.minimum (h : Safe T a D u (widthMap H x) z) (hg : Gauge T a K)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hc : Encounter T H x z g u) (hf : Wins H u x z f)
    (hj : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hd : d < g) :
    a ≤ d * (height T.row z ⬝ᵥ f) := by
  subst d
  apply le_of_not_gt
  intro hl
  obtain ⟨_,hp,hh,_⟩ := Gulf.admit hg.size hg.symmetry hg.solitary h.low hx he hf rfl rfl hl
  exact hd.not_ge ((h.alone rfl hc hp).le.trans hh)

theorem Safe.accept (h : Safe T a D u (widthMap H x) z)
    (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hc : Encounter T H x z g u) (hp : 0 < g)
    (hf : Above T.row (widthMap H x) z f (1-u))
    (hl : (height T.row z ⬝ᵥ f)*g ≤ Gulf.depth T * (D*T.eps)) :
    Wins H u x z f := by
  refine ⟨Gulf.short hx he.tall hf h.unit.2 (lt_of_mul_lt_mul_right ?_ hp.le),hf⟩
  rw [mul_assoc]
  exact hl.trans_lt (mul_lt_mul_of_pos_left (h.deep rfl hx he.tall hc) (Gulf.depth_pos T))

end Swell

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
