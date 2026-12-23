module
public import Witness.Matching
/-! One word simultaneously controls O(r) prescribed pair counts. -/
@[expose] public section
noncomputable section
namespace Witness.Random
open Finset

theorem simultaneous {r : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hr : 64 / δ^4 < (r : ℝ))
    {J : Type} [Fintype J] (hj : Fintype.card J ≤ 16*r) (F : J → Word r → ℝ)
    (h : ∀ j, ∑ w, (F j w)^4 ≤ 4*(r : ℝ)^2 * Fintype.card (Word r)) :
    ∃ w, ∀ j, |F j w| < δ * r := by
  have hp : 0 < (r : ℝ) := lt_trans (by positivity) hr
  have hs := (div_lt_iff₀ (show 0 < δ^4 by positivity)).mp hr
  have hcard : (Fintype.card J : ℝ) ≤ 16*r := by exact_mod_cast hj
  have hx : (0 : ℝ) < Fintype.card (Word r) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  by_contra! hn
  have hc : ∑ _ : Word r, (δ*r)^4 ≤ ∑ w, ∑ j, (F j w)^4 := by
    refine sum_le_sum fun w _ => ?_
    obtain ⟨j,hj'⟩ := hn w
    have hw := pow_le_pow_left₀ (by positivity) hj' 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (F j w)^4)] at hw
    exact hw.trans (single_le_sum (f := fun i => (F i w)^4)
      (fun _ _ => by positivity) (mem_univ j))

  rw [sum_comm] at hc
  have he := hc.trans (sum_le_sum (s := univ) (fun j _ => h j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at he
  linarith [mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ 4*(r : ℝ)^2 * Fintype.card (Word r)),
    mul_lt_mul_of_pos_right hs (by positivity : 0 < (r : ℝ)^3 * Fintype.card (Word r))]

abbrev Family (r : ℕ) := Fin r × Bool × Bool × Bool × Bool

theorem word_exists {r : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hr : 64 / δ^4 < (r : ℝ))
    (S : ℕ → Bool → Finset ℕ)
    (hs : ∀ d e, ∀ i ∈ S d e, i+d < r) :
    ∃ w : Word r, ∀ d, 0 < d → d ≤ r → ∀ t a b e,
      |total (matching (S d t) d e) (score r d a b) w| < δ*r := by
  let F := fun z : Family r =>
    total (matching (S (z.1.val+1) z.2.1) (z.1.val+1) z.2.2.2.2)
      (score r (z.1.val+1) z.2.2.1 z.2.2.2.1)

  have hj : Fintype.card (Family r) ≤ 16*r := by
    simp [Family]
    omega
  obtain ⟨w,hw⟩ := simultaneous hd hr hj F (fun z => fourth_bound
    (Nat.succ_pos z.1.val) (hs _ z.2.1) _ _ _)
  refine ⟨w,?_⟩
  rintro (_|d) h hd' t a b e
  · omega
  exact hw (⟨d,by omega⟩,t,a,b,e)
end Witness.Random
