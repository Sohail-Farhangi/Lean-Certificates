module

public import PCoeff.EmberWithin
public import PCoeff.GlowObstruction
public import PCoeff.GlowCrowded

/-! # The exit scale of a residual displacement -/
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
namespace Flare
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


def amp (T : Shining π) := 1 + 2 / T.eps

theorem ample' (T : Shining π) : 1 ≤ amp T :=
  le_add_of_nonneg_right (div_nonneg zero_le_two T.small.le)

theorem exit (hx : x ∈ slice T.R) (hd : T.eps/2 < d * den H x) (i : Fin k) :
    0 < d ∧ ((den H x)⁻¹ • x) i ≤ amp T*d := by
  have he := T.small
  have hh : 0 < den H x := mass_pos (T.cut.loop H).positiveColumns.col hx.2
  have hp := pos_of_mul_pos_left ((half_pos he).trans hd) hh.le
  have h₀ : x i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hx.2.1 j)
    (Finset.mem_univ i)).trans_eq hx.2.2
  refine ⟨hp,(inv_mul_le_iff₀ hh).mpr (h₀.trans ?_)⟩
  unfold amp
  field_simp
  linarith only [hd,mul_pos (mul_pos he hh) hp]

end Flare

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
