module

public import PCoeff.SurfNoPin
public import PCoeff.SurfChoose

/-! # Negligibility of pinned returns in every fixed compact product interval -/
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
namespace Surf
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


def bounded (T : Shining π) (δ L u : ℝ) :=
  {y : Joint k | y.2 ∈ inlet T.row T.L ∧
    ∃ H : Block T.row T.L T.R 1, ∃ x ∈ slice T.R, widthMap H x = y.1 ∧
    ∃ f, Wins H u x y.2 f ∧
      |T.row.jump y.1 ⬝ᵥ f| * (height T.row y.2 ⬝ᵥ f) ∈ Icc δ L ∧
      Pin H x y.2 f δ}

theorem compact (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hδ : 0 < δ) (hL : 0 < L) : Small T (bounded T δ L) := by
  obtain ⟨a,K,hg⟩ := gauge hk ht hr
  obtain ⟨b,c,A,N,Q,C,D,R,h⟩ := terms hg hδ hL
  have hc := zero_lt_one.trans_le h.base
  have hp := zero_lt_one.trans_le h.r_ge
  have hp' := hp.trans_le (reserve_ge k R)
  rw [Swell.small_iff]
  filter_upwards [entrants T,h.budget,hg.clear zero_lt_one hp,hg.clear zero_lt_one hp',
    hg.safe hc h.pos.le,hg.clear hc hp']
  rintro ⟨u,y,z⟩ he hB h₁ h₂ h₃ h₄ ⟨hz,H,x,hx,hy,f,hf,hl,hP⟩
  change widthMap H x = y at hy
  subst y
  simp only [one_mul] at h₁ h₂
  change |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f) ∈ Icc δ L at hl
  rw [mul_comm] at hl
  exact h.no_pin hx hz (he hz (width_apply T.cut H hx).1) hf rfl hl.1 hl.2 hB h₁ h₂ h₃ h₄ hP

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
