module

public import PMix.ZipTo

/-! # Signed edges and the two west rules -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Fin.CommRing

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    {X : Type*} {P : ℝ → ℝ → X} {H : Motion X} {d : ℝ}

def Edges (B : Board e n) (H : Motion X) (P : ℝ → ℝ → X) (d : ℝ) :=
  ∀ i y, y ∈ Ico (-B.low i) (B.high i) → ∀ u ∈ Ioc 0 d,
    H.move (-u) (B.left P i 0 y) = B.right P (sector i y) (-u) y

def Ends (B : Board e n) (H : Motion X) (P : ℝ → ℝ → X) (d : ℝ) :=
  (∀ (i : Fin (n+1)) t, t ∈ Ico 0 (B.a (Fin.val i)) → West H P d (B.L i) t) ∧
  (∀ (i : Fin (n+1)) t, t ∈ Ico (B.a (n+1) - B.a (i.val+1)) 0 → West H P d (B.R i) t)

theorem Ends.edges (F : Ends B H P d) (E : Over B P) (C : B.Rows) (hd : d ≤ e) :
    Edges B H P d := by
  intro i y hy u hu
  by_cases h : y < 0
  · rw [sector,ite_eq_left h,E.from_lower,Board.right]
    exact F.1 (lower i) _ ⟨by linarith [hy.1],
      by change B.low i + y < B.low i; linarith⟩ u hu
  rw [sector,ite_eq_right h,E.from_upper,E.to_upper C _ _ ⟨hu.1,hu.2.trans hd⟩]
  apply F.2 _ _ _ u hu
  rw [Fin.val_castSucc,Board.high]
  exact ⟨by linarith,by unfold Board.high at hy; linarith [hy.2]⟩

end PMix.Zip
