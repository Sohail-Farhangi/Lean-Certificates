module

public import PMix.ZipFrom

/-! # Two descriptions of the right side of a slit -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

namespace Over
variable (E : Over B P) (C : B.Rows)
include E C

theorem approach (q : Fin n) (y : ℝ) {u : ℝ} (hu : u ∈ Ioc 0 (e:ℝ)) :
    P (B.L (lower q) + (B.w (lower q) - u)) (B.a ((lower q).val+1) + y) =
      P (B.L q.succ + -u) (B.a q.succ.val + y) := by
  rw [B.step,Fin.val_succ]
  by_cases hq : q = 0
  · subst q
    have hm : B.w 0 - u ∈ Ico 0 (B.w 0) :=
      ⟨sub_nonneg.mpr (hu.2.trans (B.wide _).le),sub_lt_self _ hu.1⟩
    rw [lower_zero,Fin.val_last,Fin.castSucc_zero,Fin.val_zero,sub_eq_add_neg,← add_assoc,
      C.leftEnd,add_assoc (B.L 0)]
    have hh := E 0 _ hm (B.a (n+1)+y)
    have he : B.r 0 + (B.a (n+1)+y) = B.a (0+1) + y := by
      rw [B.vert.roof,Fin.val_zero,B.vert.zero]
      ring
    rw [he,sub_eq_add_neg,← add_assoc (B.R _),C.rightEnd] at hh
    exact hh.symm
  rw [lower_pos hq,Fin.val_castSucc,sub_eq_add_neg,add_assoc]

theorem to_upper (i : Fin n) (y : ℝ) {u : ℝ} (hu : u ∈ Ioc 0 (e:ℝ)) :
    B.right P (i+2) (-u) y = P (B.R i.castSucc-u) (-B.high i+y) := by
  have hh : B.w i.succ - u ∈ Ico 0 (B.w i.succ) :=
    ⟨sub_nonneg.mpr (hu.2.trans (B.wide _).le),sub_lt_self _ hu.1⟩
  have ha := E.approach C (i+1) y hu
  rw [Board.lower_add] at ha
  rw [Board.right,Board.low,← one_add_one_eq_two,← add_assoc,Board.lower_add,
    ← ha,C.down,add_sub_assoc,← E _ _ hh]
  rw [B.vert.roof,Board.high,Fin.val_succ]
  congr 1
  ring

end Over
end PMix.Zip
