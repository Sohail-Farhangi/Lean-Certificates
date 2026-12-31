module

public import PCoeff.BackTile
public import PCoeff.BracketBoost

/-! # Exponential control along a prescribed return history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))


def ratio (J : List (Arrow (Fin k))) := 1 - (Speed.length J)⁻¹/2

include C in
theorem Cut.pos_inv (w : List (Arrow (Fin k))) :
    (Speed.length w)⁻¹ ∈ Set.Ioo (0:ℝ) 1 := by
  have h := C.large.trans_le (Speed.length_ge w)
  exact ⟨inv_pos.mpr (zero_lt_one.trans h),inv_lt_one_of_one_lt₀ h⟩

include C in
theorem Cut.ratio_mem : ratio J ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h,h'⟩ := C.pos_inv J
  rw [ratio,Set.mem_Ioo]
  constructor <;> linarith

variable {η R : ℝ}

include C hs

theorem near_one (h : Near r x y η R) (i : Gaps r A J) :
    Near r (undo (Rauzy.segment A J i.val) x) (undo (Rauzy.segment A J i.val) y)
      η (ratio J*R) := by
  obtain ⟨h₀,h₁⟩ := C.pos_inv J
  have : NeZero k := C.ne
  have he : (Speed.length J)⁻¹ * Speed.length J ≤ 1 :=
    (inv_mul_cancel₀ (Speed.length_pos (k:=k) J).ne').le
  rw [Rauzy.segment,List.append_assoc]
  refine h.pass C.right (i.property.1.append C.left) hs.1 C.rp h₀ h₁.le he ?_
  rw [← List.append_assoc]
  obtain ⟨_,_,_,h',_⟩ := h
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast C.rank : (2:ℝ) ≤ k) h'.pos.le).trans
    (gain_after (C.right.append i.property.1) C.left hs.1 C.lp h'.right)

theorem near_many (h : Near r x y η R) (w : List (Gaps r A J)) :
    Near r (undo (Rauzy.expand w) x) (undo (Rauzy.expand w) y)
      η (ratio J ^ w.length * R) := by
  induction w generalizing x y R with
  | nil => simpa [Rauzy.expand,undo,product] using h
  | cons i w ih =>
    have he : Rauzy.expand (i::w) = Rauzy.segment A J i.val ++ Rauzy.expand w := rfl
    simp only [he,undo_append (segment_walk C.left C.right i.property.1)
      (expand_walk C.left C.right w),List.length_cons,pow_succ,mul_assoc]
    exact ih (near_one C hs h i)

end Return

end PMix.Fixed
