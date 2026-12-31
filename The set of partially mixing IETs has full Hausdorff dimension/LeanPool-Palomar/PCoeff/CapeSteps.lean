module

public import PCoeff.CapeSchedule

/-! # A grid with enough samples for all bounded comparison products -/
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
namespace Cape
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


theorem Schedule.width (hs : Schedule k b₁ L c₁ A₀ N₀)
    (hh : 0 < h₁) (ht : 0 ≤ t) (hg : |g| ≤ k*(b₁*d)) (hl : t*d ≤ L)
    (hb : c₁ < b*h₁) : 10*(t/A₀/h₁*|g|) < b := by
  have hA : (0:ℝ) < A₀ := by exact_mod_cast (show 0 < A₀ from lt_of_lt_of_le (by decide) hs.many)
  have hB := zero_le_one.trans hs.broad
  have he : 10*(t/A₀/h₁*|g|) = 10*(t*|g|)/(A₀*h₁) := by ring
  rw [he,div_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hg ht,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (k:ℝ)*b₁ by positivity),hs.fast,
    mul_lt_mul_of_pos_left hb hA]

theorem Schedule.steps (hs : Schedule k b₁ L c₁ A₀ N₀)
    (ht : 0 < t) : 0 < t/A₀ ∧ 3*(t/A₀) ≤ t ∧ 3*t < ((3*A₀+1:ℕ):ℝ)*(t/A₀) := by
  have hA : (3:ℝ) ≤ A₀ := by exact_mod_cast hs.many
  have hA' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hA
  have h := div_pos ht hA'
  have he := div_mul_cancel₀ t hA'.ne'
  push_cast
  refine ⟨h,?_,?_⟩ <;> linarith only [he,h,mul_le_mul_of_nonneg_right hA h.le]

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
