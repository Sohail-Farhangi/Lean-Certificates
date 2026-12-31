module

public import PCoeff.LocalScore

/-! # Pulling the lower bound through a bounded path with room to spare -/
@[expose] public section
noncomputable section
open PMix.Rauzy Finset Filter
namespace PMix.Fixed.Speed

variable {α : Type*} [DecidableEq α] {r p q : Rows α} {N n : ℕ}
  {g : Rows α → (α → ℝ) → ℝ} {M D K T η : ℝ} {R : Finset α} {x : α → ℝ}


abbrev Qualifies (α : Type*) := ℝ → ℝ → (Rows α → (α → ℝ) → ℝ) → Prop

def Lower (r : Rows α) (Q : Qualifies α) (R : Finset α) (P : Rows α → Prop) (K : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D : ℝ in atTop,
    ∀ M g, Local r M D g → Q M D g →
    ∀ p, Reach r p → P p → ∀ x, Tall x →
      Large R x M → (∀ i, x i ≤ K*M) → ε ≤ g p x

variable {Q : Qualifies α}

theorem pull (hr : r.Valid) {P : Rows α → Prop} (he : ∀ p, Exposed p R → P p)
    (h : ∀ K : ℝ, 1 ≤ K → Lower r Q R P K) (m : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    Lower r Q R (fun p ↦ ∃ q, Short p q m ∧ P q) K := by
  induction m generalizing K with
  | zero =>
    obtain ⟨ε,hε,hg⟩ := h K hK
    refine ⟨ε,hε,?_⟩
    filter_upwards [hg] with D hD M g S U p hp hs
    obtain ⟨q,⟨l,hl,hl'⟩,hq⟩ := hs
    have hz : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl')
    subst l
    cases hl
    exact hD _ _ S U _ hp hq
  | succ m ih =>
    obtain ⟨ε,hε,hg⟩ := h K hK
    obtain ⟨δ,hδ,hh⟩ := ih (2*K) (by linarith)
    have hu : 0 < K := zero_lt_one.trans_le hK
    refine ⟨min ε ((2*K)⁻¹*δ), lt_min hε (by positivity), ?_⟩
    filter_upwards [hg,hh,eventually_ge_atTop (2*K)] with D hg' hh' hd M g S U p hp hq' x hx hL hb
    obtain ⟨q,⟨l,hl,hs⟩,hq⟩ := hq'
    have hM := S.pos
    by_cases hstart : P p
    · exact (min_le_left _ _).trans (hg' M g S U p hp hstart x hx hL hb)
    cases hl with
    | nil => exact (hstart hq).elim
    | @cons p t q e l hs₁ hw =>
      have hmem : e.loser ∈ R := by
        by_contra hm
        exact hstart (he p ⟨_,_,hs₁.ends.swap,hm⟩)
      have hh'' := hh' M g S U t (hp.step hs₁) ⟨q,⟨l,hw,Nat.le_of_succ_le_succ hs⟩,hq⟩
        _ (hx.after_gain e.winner e.loser) (hL.gain hx _ _) (fun i ↦ by
          rw [mul_assoc]
          exact gain_bound hb _ _ _ (mul_pos hu hM).le)
      exact (min_le_right _ _).trans ((mul_le_mul (hx.odds_lower hu hb _ (hL _ hmem))
        hh'' hδ.le (hx.odds_pos _ _).le).trans (S.one hr hp hs₁ hx hb hK hd))


end PMix.Fixed.Speed
