module

public import PMix.ZipConcrete
public import PMix.ZipEnds

/-! # Starting the induction at a reversal -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

theorem initial (C : B.Rows) (hd : d ≤ e) :
    Chart C.H C.put d (reversal n) B.w (inc n B.a) := by
  obtain ⟨hl,hr⟩ := positions C
  obtain ⟨E,F⟩ := concrete C hd
  constructor
  · rw [roof_inc B.vert]
    exact fun i ↦ B.band.pos.trans_le (B.large i)
  · intro i
    rw [left_inc B.vert.zero]
    by_cases hi : i.val = 0
    · rw [hi,B.vert.zero]
    exact B.band.pos.le.trans (B.band.above _ (Nat.pos_of_ne_zero hi) i.isLt)
  · intro i
    rw [right_inc B.vert.zero]
    rcases (Nat.succ_le_of_lt i.isLt).eq_or_lt with h|h
    · rw [show i.val + 1 = n+1 from h,sub_self]
    exact sub_nonpos.mpr (sub_nonneg.mp (B.band.pos.le.trans
      (B.band.below _ (Nat.succ_pos _) h)))
  · rw [hl,hr,roof_inc B.vert]
    exact E
  · rw [hl,roof_inc B.vert]
    exact fun _ _ _ _ hx hu ht ↦ C.along hx hu ht
  · intro i
    rw [hl,left_inc B.vert.zero]
    exact F.top E i
  · intro i
    rw [hr,right_inc B.vert.zero]
    exact F.bottom E C hd i

end PMix.Zip
