module

public import PMix.Arena
public import PMix.Pay

/-! # Lower bounds for nonnegative functions on the diagram

The inequality is in the superharmonic direction: at a node the value
dominates the expectation of the two child values. The label in the
denominator which has just increased is the loser, not the winner.
-/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] {r p q : Rows α}
  {g : Rows α → (α → ℝ) → ℝ} {N : ℕ} {x : α → ℝ}

structure Score (r : Rows α) (g : Rows α → (α → ℝ) → ℝ) : Prop where
  nonneg : ∀ p, Reach r p → ∀ x, Tall x → 0 ≤ g p x
  split : ∀ {p q s : Rows α} {e f : Arrow α},
    Reach r p → Step p e q → Step p f s →
    f.winner = e.loser → f.loser = e.winner →
    ∀ x, Tall x →
      odds e.winner e.loser x * g q (gain e.winner e.loser x) +
      odds f.winner f.loser x * g s (gain f.winner f.loser x) ≤ g p x

def Exposed (p : Rows α) (R : Finset α) := ∃ a b, Ends p a b ∧ a ∉ R

variable {R : Finset α}

omit [DecidableEq α] in
theorem Exposed.opp (h : Exposed p R) (hplay : ∃ a b, a ≠ b ∧ Ends p a b) :
    ∃ a b, Ends p a b ∧ a ∉ R ∧ a ≠ b := by
  obtain ⟨a,b,he,ha⟩ := h
  obtain ⟨i,j,hij,hh⟩ := hplay
  refine ⟨a,b,he,ha,?_⟩
  rcases he.eq_or_swap hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hij
  · exact hij.symm

omit [DecidableEq α] in
theorem Arena.play_at (H : Arena r N) (hp : Reach r p) :
    ∃ a b, a ≠ b ∧ Ends p a b := hp.choose_spec.ends H.play

theorem Score.one (S : Score r g) (hr : r.Valid)
    (hp : Reach r p) {e : Arrow α} (h : Step p e q) (hx : Tall x) :
    odds e.winner e.loser x * g q (gain e.winner e.loser x) ≤ g p x := by
  obtain ⟨f,s,hf,hw,hl⟩ := h.ends.swap.move (hp.valid hr) h.1.symm
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (hx.odds_pos _ _).le (S.nonneg _ (hp.step hf) _ (hx.after_gain _ _))))
    (S.split hp h hf hw hl x hx)

/-- A terminal estimate at scale M and distortion K. There is no
uniform lower bound required of a height not in R. -/
def LowerAt (r : Rows α) (g : Rows α → (α → ℝ) → ℝ)
    (R : Finset α) (P : Rows α → Prop) (K : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p, Reach r p → P p → ∀ x, Tall x →
    ∀ M : ℝ, 0 < M → Large R x M → (∀ i, x i ≤ K*M) → ε ≤ g p x

/-- Pull the bound back along a short walk. We stop early if a small
label is exposed; until then both heights are above the threshold. -/
theorem Score.pull (S : Score r g) (hr : r.Valid) {P : Rows α → Prop}
    (he : ∀ p, Exposed p R → P p)
    (h : ∀ K : ℝ, 1 ≤ K → LowerAt r g R P K) (m : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    LowerAt r g R (fun p ↦ ∃ q, Short p q m ∧ P q) K := by
  induction m generalizing K with
  | zero =>
    obtain ⟨ε,hε,hg⟩ := h K hK
    refine ⟨ε,hε,?_⟩
    rintro p hp ⟨q,⟨l,hl,hs⟩,hq⟩
    have hz : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs)
    subst l
    cases hl
    exact hg p hp hq
  | succ m ih =>
    obtain ⟨ε,hε,hg⟩ := h K hK
    obtain ⟨δ,hδ,hh⟩ := ih (2*K) (by linarith)
    have hu : 0 < K := zero_lt_one.trans_le hK
    refine ⟨min ε ((2*K)⁻¹*δ), lt_min hε (by positivity), ?_⟩
    rintro p hp ⟨q,⟨l,hl,hs⟩,hq⟩ x hx M hM hL hb
    by_cases hstart : P p
    · exact (min_le_left _ _).trans (hg p hp hstart x hx M hM hL hb)
    cases hl with
    | nil => exact (hstart hq).elim
    | @cons p t q e l hs₁ hw =>
      have hmem : e.loser ∈ R := by
        by_contra hm
        exact hstart (he p ⟨_,_,hs₁.ends.swap,hm⟩)
      have hh' := hh t (hp.step hs₁) ⟨q,⟨l,hw,Nat.le_of_succ_le_succ hs⟩,hq⟩
        _ (hx.after_gain e.winner e.loser) M hM (hL.gain hx _ _) (fun i ↦ by
          rw [mul_assoc]
          exact gain_bound hb _ _ _ (mul_pos hu hM).le)
      exact (min_le_right _ _).trans ((mul_le_mul (hx.odds_lower hu hb _ (hL _ hmem))
        hh' hδ.le (hx.odds_pos _ _).le).trans (S.one hr hp hs₁ hx))

end PMix.Rauzy
