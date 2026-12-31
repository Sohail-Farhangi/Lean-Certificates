module

public import PCoeff.MoorAwayPin

/-! # The residue is covered outside a null set -/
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


theorem pin_cover (hk : 4 ≤ k) (hr : Solitary T.row) (ha : 0 < a)
    (hR : 2 ≤ R) (hR' : 2/a ≤ R) (hu : 0 < u) (hg : Gently T.toChanneled u)
    (hb : 2*R*wallRate T*u < 1) :
    residue T a u ≤ᵐ[pairedLaw T.row T.L T.R]
      exiled T a R u ∪ facingHits T (levy T R) u := by
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨y,z⟩ h₀ h₁ ⟨hz,H,x,hx,hy,f,hf,hl,hp⟩
  change widthMap H x = y at hy
  subst y
  have he : Entrance T (widthMap H x) z :=
    ⟨(width_apply T.cut H hx).1,inlet_source hz,h₀,h₁⟩
  have hd : 0 < |T.row.jump (widthMap H x) ⬝ᵥ f| := by
    by_contra! h
    have hz' := le_antisymm h (abs_nonneg _)
    rw [hz',zero_mul] at hl
    exact ha.not_ge hl
  exact (pin_away hk hr hR hR' hu hg hb hx hz he hf rfl hd hp).imp_left
    fun h ↦ ⟨hz,H,x,hx,rfl,f,hf,hl,h⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
