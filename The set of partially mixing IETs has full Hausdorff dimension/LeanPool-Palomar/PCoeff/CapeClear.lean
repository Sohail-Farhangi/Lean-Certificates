module

public import PCoeff.CapeSchedule

/-! # The two scale inequalities separating the width and the test errors -/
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


theorem Schedule.clear (hs : Schedule k b₁ L c₁ A₀ N₀) (hr : ready A₀ N₀ c₁ R)
    (hd : 0 < d) (hh : 0 < h₁) (hl : R*(h₁*d) < 1) :
    2*(A₀:ℝ)*need N₀*(h₁*d) < c₁ ∧ 2*((N₀:ℝ)+1)*d*h₁ < c₁ := by
  have he : 2*(A₀:ℝ)*need N₀*(h₁*d) < c₁ := by
    refine (mul_le_mul_of_nonneg_right hr.2 (mul_pos hh hd).le).trans_lt ?_
    linarith only [mul_lt_mul_of_pos_right hl hs.positive]
  have hA : (1:ℝ) ≤ A₀ := by exact_mod_cast (show 1 ≤ A₀ from le_trans (by decide) hs.many)
  have hN : (N₀:ℝ)+1 ≤ need N₀ := by
    unfold need
    linarith only [sq_nonneg (N₀:ℝ),Nat.cast_nonneg (α:=ℝ) N₀]
  have h₁' := hN.trans (le_mul_of_one_le_left (need_pos N₀).le hA)
  exact ⟨he,by linarith only [he,mul_le_mul_of_nonneg_right h₁' (mul_pos hh hd).le]⟩

theorem Schedule.time (hs : Schedule k b₁ L c₁ A₀ N₀) (hr : ready A₀ N₀ c₁ R)
    (hd : 0 < d) (hh : 0 < h₁) (hl : R*(h₁*d) < 1)
    (he : c₁/2 < t*|g|) : need N₀*d ≤ (t/A₀)/h₁*|g| := by
  have hA : (0:ℝ) < A₀ := by exact_mod_cast (show 0 < A₀ from lt_of_lt_of_le (by decide) hs.many)
  rw [show t/↑A₀/h₁ = t/(↑A₀*h₁) by ring,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [(hs.clear hr hd hh hl).1,he]

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
