module

public import PMix.ZipEdges

/-! # The concrete chart satisfies both west rules -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

theorem Edges.top (F : Edges B H P d) (E : Over B P)
    (i : Fin (n+1)) (t : ℝ) (ht : t ∈ Ico 0 (B.a i.val)) : West H P d (B.L i) t := by
  cases i using Fin.cases with
  | zero => simp [B.vert.zero] at ht
  | succ j =>
    let k := j+1
    have hk : lower k = j.succ := Board.lower_add j
    have hx : B.low k = B.a j.succ.val := by rw [Board.low,hk]
    have hn : t - B.low k < 0 := by rw [hx]; linarith [ht.2]
    have hs : t - B.low k ∈ Ico (-B.low k) (B.high k) :=
      ⟨by linarith [ht.1],by linarith [B.high_ge k,B.band.pos]⟩
    intro u hu
    have he := F k _ hs u hu
    rw [sector,ite_eq_left hn,E.from_lower,Board.right,add_sub_cancel,hk] at he
    exact he

theorem Edges.bottom (F : Edges B H P d) (E : Over B P) (C : B.Rows) (hd : d ≤ e)
    (i : Fin (n+1)) (t : ℝ) (ht : t ∈ Ico (B.a (n+1)-B.a (i.val+1)) 0) :
    West H P d (B.R i) t := by
  cases i using Fin.lastCases with
  | last => simp at ht
  | cast j =>
    rw [Fin.val_castSucc] at ht
    have hn : ¬ B.high j + t < 0 := by unfold Board.high; linarith [ht.1]
    have hs : B.high j+t ∈ Ico (-B.low j) (B.high j) :=
      ⟨by linarith [B.low_ge j,B.band.pos],by linarith [ht.2]⟩
    intro u hu
    have he := F j _ hs u hu
    rw [sector,ite_eq_right hn,E.from_upper,E.to_upper C _ _ ⟨hu.1,hu.2.trans hd⟩,
      neg_add_cancel_left] at he
    exact he

end PMix.Zip
