module

public import PCoeff.ShortPull
public import PCoeff.RaiseLabels

/-! # One more large coordinate before the ceiling -/
@[expose] public section
noncomputable section
open PMix.Rauzy Finset Filter
namespace PMix.Fixed.Speed

variable {α : Type*} [DecidableEq α] {r p q : Rows α} {N n : ℕ}
  {g : Rows α → (α → ℝ) → ℝ} {M D K T η : ℝ} {R : Finset α} {x : α → ℝ}

variable [Fintype α] [Nonempty α] {Q : Qualifies α}


def Prepared (r : Rows α) (Q : Qualifies α) (R : Finset α) :=
  ∀ K : ℝ, 1 ≤ K → Lower r Q R (fun _ ↦ True) K

theorem improve (h : ∀ a ∉ R, Prepared r Q (insert a R)) (hT : 1 ≤ T) :
    ∃ η, 0 < η ∧ ∀ᶠ D : ℝ in atTop,
      ∀ M g, Local r M D g → Q M D g → Raise r g R M T η := by
  have h₀ : ∀ a : α, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D : ℝ in atTop,
      ∀ M g, Local r M D g → Q M D g → a ∉ R →
      ∀ p, Reach r p → ∀ x, Tall x → Large (insert a R) x M →
      (∀ i, x i ≤ (2*T)*M) → ε ≤ g p x := by
    intro a
    by_cases ha : a ∈ R
    · exact ⟨1,zero_lt_one,.of_forall fun _ _ _ _ _ hh ↦ (hh ha).elim⟩
    obtain ⟨ε,hε,hg⟩ := h a ha (2*T) (by linarith)
    refine ⟨ε,hε,?_⟩
    filter_upwards [hg] with D hD M g S U _ p hp
    exact hD M g S U p hp trivial
  choose ε hε hh using h₀
  obtain ⟨i,_,hi⟩ := exists_min_image univ ε univ_nonempty
  have ht := zero_lt_one.trans_le hT
  refine ⟨ε i / T,div_pos (hε i) ht,?_⟩
  filter_upwards [eventually_all.mpr hh] with D hD M g S U a ha p hp x hx hL hb
  rw [div_mul_cancel₀ _ ht.ne']
  exact (hi a (mem_univ a)).trans (hD a _ _ S U ha _ hp x hx hL hb)

theorem exposed (H : Arena r N)
    (h : ∀ a ∉ R, Prepared r Q (insert a R)) (K : ℝ) (hK : 1 ≤ K) :
    Lower r Q R (fun p ↦ Exposed p R) K := by
  let T := K + K ^ R.card
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hu : K ≤ T := le_add_of_nonneg_right (by positivity)
  have hT := hK.trans hu
  obtain ⟨η,hη,hg⟩ := improve h hT
  refine ⟨η,hη,?_⟩
  filter_upwards [hg,eventually_ge_atTop (2*T)] with D hD hd M g S U p hp hex x hx hL hb
  have hM := S.pos
  obtain ⟨n,hn⟩ := exists_nat_gt ((Fintype.card α : ℝ) * (T*M) - ∑ i, x i)
  have hc : 1 ≤ T - pay R x M := by
    unfold T
    linarith only [pay_le (R := R) hM hx hb,hK]
  apply (le_mul_of_one_le_right hη.le hc).trans
  exact S.budget H hT hη (hD _ _ S U) hd n hp hex hx hL
    (fun i ↦ (hb i).trans (mul_le_mul_of_nonneg_right (by linarith) hM.le))
    (by linarith only [hn])

end PMix.Fixed.Speed
