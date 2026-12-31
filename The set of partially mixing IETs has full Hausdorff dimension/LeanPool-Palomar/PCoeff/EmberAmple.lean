module

public import PCoeff.SparkQuantized

/-! # Uniform lower area for every exit column after trimming -/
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


def minimum (T : Shining π) := (Speed.length T.L)⁻¹ * ((Speed.length T.L)⁻¹ * (T.eps/2))

theorem positive (T : Shining π) : 0 < minimum T := by
  have := fee_pos T.cut
  have := T.small
  unfold minimum
  positivity

theorem ample (ht : Peak.Symmetric T) (hx : x ∈ slice T.R) (hz : z ∈ source T.row T.L)
    (hs : |s| * den H x ≤ T.eps/2) (i : Fin k) :
    minimum T ≤ height T.row (undo (spell H) z) i * (((den H x)⁻¹ • x) i - |s|) := by
  have h₀ := fee_pos T.cut
  have h₂ := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (den_le T.cut H hx) h₀.le).trans
      (dual_floor T.cut T.standard H hz)) h₀.le).trans (boost_min T.cut T.standard hz H i)
  have hd : 0 < den H x := mass_pos (T.cut.loop H).positiveColumns.col hx.2
  have hm : T.eps/2 ≤ den H x * (((den H x)⁻¹ • x) i - |s|) := by
    rw [Pi.smul_apply,smul_eq_mul,mul_sub,mul_inv_cancel_left₀ hd.ne']
    linarith only [hs,(ht.1 _ hx).1 i]
  have h₁ := pos_of_mul_pos_right ((half_pos T.small).trans_le hm) hd.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ h₁.le)
  unfold minimum
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm h₀.le) h₀.le

end Ember

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
