module

public import PCoeff.LengthBounds
public import PCoeff.Spelling

/-! # A positive cut and the linear growth of its roof -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}


structure Cut (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) : Prop where
  rank : 2 ≤ k
  access : ∃ N, Arena r N
  left : Walk r A r
  right : Walk r J r
  lp : ∀ i j, 0 < product ℝ A i j
  rp : ∀ i j, 0 < product ℝ J i j

namespace Cut
variable (C : Cut r A J)
include C

theorem ne : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0<2) C.rank)⟩
theorem large : 1 < (k:ℝ) := by exact_mod_cast (show 1 < k from C.rank)

theorem grows (w : List (Gaps r A J)) :
    (k:ℝ)^w.length ≤ Speed.length (Rauzy.expand w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.length_nil,pow_zero]
    exact C.large.le.trans (Speed.length_ge _)
  | append_singleton w i ih =>
    have he : Rauzy.expand (w++[i]) =
        (Rauzy.expand w ++ (J ++ i.val)) ++ A := by
      simp [Rauzy.expand,Rauzy.segment]
    rw [he,List.length_append,List.length_singleton,pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih.trans (Speed.length_mono _ _))
      (Nat.cast_nonneg _)).trans (Speed.length_boost C.lp _)

theorem loop (w : Block r A J n) : Walk r (spell w) r :=
  walk C.left C.right w

theorem growth (w : Block r A J n) :
    (k:ℝ)^n ≤ Speed.length (spell w) := by
  simpa only [spell,List.length_ofFn] using C.grows (List.ofFn w)

end Cut

end Return

end PMix.Fixed
