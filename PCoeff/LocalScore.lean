module

public import PMix.Balance

/-! # Superharmonic scores with a finite height horizon -/
@[expose] public section
noncomputable section
open PMix.Rauzy Finset Filter
namespace PMix.Fixed.Speed

variable {α : Type*} [DecidableEq α] {r p q : Rows α} {N n : ℕ}
  {g : Rows α → (α → ℝ) → ℝ} {M D K T η : ℝ} {R : Finset α} {x : α → ℝ}


structure Local (r : Rows α) (M D : ℝ) (g : Rows α → (α → ℝ) → ℝ) : Prop where
  pos : 0 < M
  safe : ∀ p, Reach r p → ∀ x, Tall x → (∀ i, x i ≤ D*M) → 0 ≤ g p x
  split : ∀ {p q s : Rows α} {e f : Arrow α},
    Reach r p → Step p e q → Step p f s →
    f.winner = e.loser → f.loser = e.winner →
    ∀ x, Tall x →
      odds e.winner e.loser x * g q (gain e.winner e.loser x) +
      odds f.winner f.loser x * g s (gain f.winner f.loser x) ≤ g p x

theorem room (h : ∀ i, x i ≤ K*M) (hm : 0 < M) (hK : 1 ≤ K) (hd : 2*K ≤ D)
    (a b i : α) : gain a b x i ≤ D*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hm.le)
  rw [mul_assoc]
  exact gain_bound h _ _ _ (mul_pos (zero_lt_one.trans_le hK) hm).le

theorem Local.one (S : Local r M D g) (hr : r.Valid)
    (hp : Reach r p) {e : Arrow α} (he : Step p e q) (hx : Tall x)
    (h : ∀ i, x i ≤ K*M) (hk : 1 ≤ K) (hd : 2*K ≤ D) :
    odds e.winner e.loser x * g q (gain e.winner e.loser x) ≤ g p x := by
  obtain ⟨f,s,hf,hw,hl⟩ := he.ends.swap.move (hp.valid hr) he.1.symm
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (hx.odds_pos _ _).le
    (S.safe _ (hp.step hf) _ (hx.after_gain _ _) (room h S.pos hk hd _ _))))
    (S.split hp he hf hw hl x hx)

end PMix.Fixed.Speed
