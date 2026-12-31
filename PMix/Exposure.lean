module

public import PMix.Score
public import Mathlib.Tactic.LinearCombination

/-! # Escaping a proper set of large heights

When a small label is exposed, a large winner is a success. For the
other child the change of volume cancels the growth of the height
product. The induction uses a strict upper bound on the remaining
number of steps before either event, not a uniform stopping time.
-/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] {r p q : Rows α}
  {g : Rows α → (α → ℝ) → ℝ} {N : ℕ} {x : α → ℝ}
  {R : Finset α} {M T η : ℝ}

def Improved (r : Rows α) (g : Rows α → (α → ℝ) → ℝ) (R : Finset α) (T η : ℝ) : Prop :=
  ∀ a ∉ R, ∀ p, Reach r p → ∀ x, Tall x → ∀ M : ℝ, 0 < M → Large (insert a R) x M →
    (∀ i, x i ≤ (2*T)*M) → η*T ≤ g p x

omit [DecidableEq α] in
theorem mix_normal {a b : α} (hx : Tall x) (η T P u v : ℝ)
    (hu : η*(T-P) ≤ u) (hv : η*(T-P) ≤ v) :
    η*(T-P) ≤ odds a b x * u + odds b a x * v := by
  have he := hx.odds_add a b
  exact le_trans (by rw [← add_mul,he,one_mul])
    (add_le_add (mul_le_mul_of_nonneg_left hu (hx.odds_pos _ _).le)
      (mul_le_mul_of_nonneg_left hv (hx.odds_pos _ _).le))

omit [DecidableEq α] in
theorem mix_special {a b : α} (hx : Tall x) (η T P Q u v : ℝ)
    (he : odds a b x * Q = P)
    (hu : η*(T-Q) ≤ u) (hv : η*T ≤ v) :
    η*(T-P) ≤ odds a b x * u + odds b a x * v := by
  calc
    _ = odds a b x * (η*(T-Q)) + odds b a x * (η*T) := by
      rw [← he]
      linear_combination -(η*T) * hx.odds_add a b
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu (hx.odds_pos _ _).le)
      (mul_le_mul_of_nonneg_left hv (hx.odds_pos _ _).le)

variable [Fintype α]

/-- One layer of the induction, with the remaining-height budget n. -/
theorem Score.budget (S : Score r g) (H : Arena r N)
    (hT : 1 ≤ T) (hη : 0 < η) (hg : Improved r g R T η)
    (hM : 0 < M) (n : ℕ) (hp : Reach r p) (hex : Exposed p R)
    (hx : Tall x) (hL : Large R x M)
    (hB : ∀ i ∉ R, x i ≤ (2*T)*M)
    (hn : (Fintype.card α : ℝ) * (T*M) < (∑ i, x i) + n) :
    η * (T - pay R x M) ≤ g p x := by
  induction n using Nat.strong_induction_on generalizing p x with
  | h n ih =>
    by_cases hhigh : T ≤ pay R x M
    · exact (mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr hhigh)).trans
        (S.nonneg _ hp _ hx)
    have hcap {i : α} (hi : i ∈ R) : x i ≤ T*M := hL.le_of_pay_le hM (le_of_not_ge hhigh) hi
    have hbound (i) : x i ≤ (2*T)*M := by
      by_cases hi : i ∈ R
      · have hl := hcap hi
        linarith only [hl, hx.pos i]
      · exact hB i hi
    by_cases hdone : ∃ a ∉ R, M ≤ x a
    · obtain ⟨a,ha,hh⟩ := hdone
      exact (mul_le_mul_of_nonneg_left (sub_le_self T (zero_le_one.trans (hL.pay_ge hM)))
        hη.le).trans (hg a ha _ hp _ hx _ hM (hL.insert hh) hbound)
    push Not at hdone
    have hb (i) : x i ≤ T*M := by
      by_cases hi : i ∈ R
      · exact hcap hi
      · exact (hdone i hi).le.trans (le_mul_of_one_le_left hM.le hT)
    have hsum : (∑ i, x i) ≤ (Fintype.card α : ℝ) * (T*M) := by
      simpa using (sum_le_sum (s := univ) (fun i _ ↦ hb i))
    have hnp : 0 < n := by
      by_contra! hn'
      have he := Nat.eq_zero_of_le_zero hn'
      rw [he,Nat.cast_zero,add_zero] at hn
      exact hsum.not_gt hn
    have step (a b : α) (ha : a ∉ R) (s : Rows α)
        (hs : Reach r s) (he : ∃ t, a ≠ t ∧ Ends s a t) :
        η * (T - pay R (gain a b x) M) ≤ g s (gain a b x) := by
      obtain ⟨t,_,he⟩ := he
      apply ih (n-1) (by omega) hs ⟨_,_,he,ha⟩ (hx.after_gain a b) (hL.gain hx a b)
      · intro i _
        rw [mul_assoc]
        exact gain_bound hb _ _ _ (mul_nonneg (zero_le_one.trans hT) hM.le)
      · rw [gain_sum,Nat.cast_sub hnp,Nat.cast_one]
        linarith only [hn,hx a]
    obtain ⟨a,b,he,ha,hne⟩ := hex.opp (H.play_at hp)
    obtain ⟨e,s,he',rfl,rfl⟩ := he.move (hp.valid H.valid) hne
    obtain ⟨f,t,hf,hw,hl⟩ := he.swap.move (hp.valid H.valid) hne.symm
    have hsplit := S.split hp he' hf hw hl x hx
    rw [hw,hl] at hsplit
    have hleft := step _ e.loser ha s (hp.step he') he'.carries
    apply le_trans _ hsplit
    by_cases hb' : e.loser ∈ R
    · apply mix_special hx _ _ _ (pay R (gain e.winner e.loser x) M) _ _
        (gain_prod_in hb' hx e.winner M) hleft
      apply hg e.winner ha t (hp.step hf) _ (hx.after_gain _ _) M hM
        (hL.extend hx hb' e.winner)
      intro i
      rw [mul_assoc]
      exact gain_bound hb _ _ _ (mul_nonneg (zero_le_one.trans hT) hM.le)
    · have hh := hf.carries
      rw [hw] at hh
      have hright := step _ e.winner hb' t (hp.step hf) hh
      unfold pay at hleft hright
      rw [gain_prod_out hb'] at hleft
      rw [gain_prod_out ha] at hright
      exact mix_normal hx _ _ _ _ _ hleft hright

end PMix.Rauzy
