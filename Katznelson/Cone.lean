module
public import Katznelson.Cube

@[expose] public section
noncomputable section
namespace Katznelson.Cubical
open Finset Hamming

variable {r k : ℕ} {ε : ℝ}

theorem cone_diff (hε : 0 < ε) (x y : Space r) (hy : Wall k y)
    {t u : ℝ} (ht : t ∈ Set.Icc 0 2) (hu : |t-u| ≤ ε)
    (j : Fin (r+1)) (hh : |x j - y j| ≤ k * ε) :
    |cone k t x j - cone k u y j| ≤ (↑(k+1) : ℝ)*ε := by
  have h₀ := ht.2
  have ha : 0 ≤ min 1 (2-t) := le_min zero_le_one (by linarith)
  have hb : |min 1 (2-t) - min 1 (2-u)| ≤ ε := by
    apply (abs_min_sub_min_le_max ..).trans
    simp only [sub_self,abs_zero,sub_sub_sub_cancel_left]
    exact max_le hε.le (by rwa [abs_sub_comm])
  unfold cone
  push_cast
  split
  · apply (abs_min_sub_min_le_max ..).trans
    rw [sub_self,abs_zero]
    exact (max_le hu hε.le).trans (by nlinarith [(abs_nonneg _).trans hh])
  refine (abs_sub_le _ (min 1 (2-t)*y j) _).trans ?_
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg ha]
  have hx := (mul_le_of_le_one_left (abs_nonneg (x j-y j)) (min_le_left 1 (2-t))).trans hh
  have hz := (mul_le_of_le_one_right (abs_nonneg _) (hy.1 j)).trans hb
  linarith

theorem advance (hε : 0 < ε) (hk : k < r) {l : List (Space r)} (bl : Cell r ε k l)
    {t u : ℝ} (ht : t ∈ Set.Icc 0 2) (hu : u ∈ Set.Icc 0 2) (htu : |t-u| ≤ ε)
    (w : List (Space r)) (hw : ∀ y ∈ w, ∃ x ∈ l, cone k t x = y ∨ cone k u x = y) :
    Cell r ε (k+1) w := by
  have hx := bl hk.le
  refine fun _ => ⟨fun z hz => ?_,fun z hz z' hz' j => ?_⟩
  · obtain ⟨x,hx',rfl|rfl⟩ := hw _ hz
    · exact next_wall (hx.1 x hx') hk ht
    exact next_wall (hx.1 x hx') hk hu
  obtain ⟨x,hx',he⟩ := hw _ hz
  obtain ⟨y,hy,he'⟩ := hw _ hz'
  have step := hx.2 x hx' y hy j
  rcases he with rfl|rfl <;> rcases he' with rfl|rfl
  · exact cone_diff hε x y (hx.1 y hy) ht (by simpa using hε.le) j step
  · exact cone_diff hε x y (hx.1 y hy) ht htu j step
  · exact cone_diff hε x y (hx.1 y hy) hu (by rwa [abs_sub_comm]) j step
  exact cone_diff hε x y (hx.1 y hy) hu (by simpa using hε.le) j step

theorem contract (r k : ℕ) (hε : 0 < ε) : Contracts (Cell r ε) k id := by
  by_cases hk : k < r
  case neg =>
    exact .step (fun _ _ _ _ h => (by omega : False).elim)
      (.done 0 (fun _ _ h => (by omega : False).elim))
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  let t (i : ℕ) := 2*(i:ℝ)/N
  have h (i) (hi : i ≤ N) : t i ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by unfold t; positivity,(div_le_iff₀ hn).mpr (by gcongr)⟩
  have hc (i) (hi : i ≤ N) : Contracts (Cell r ε) k (cone k (t i)) := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have he : t N = 2 := mul_div_cancel_right₀ _ hn.ne'
      let z : Space r := fun j => if j.val = k+1 then 1 else 0
      have hz : Wall (k+1) z := by
        refine ⟨fun j => ?_,⟨⟨k+1,by omega⟩,by simp [z]⟩,fun j hj => by simp [z,ne_of_gt hj]⟩
        unfold z
        split <;> norm_num
      rw [show (cone k (t N) : Space r → Space r) = fun _ => z from
        funext fun x => funext fun j => by norm_num [cone,z,he]]
      refine .done z (fun w hw _ => ⟨fun x hx => (hw x hx).symm ▸ hz,fun x hx y hy j => ?_⟩)
      rw [hw x hx,hw y hy,sub_self,abs_zero]
      positivity
    | of_succ i hi ih =>
      have hd : |t i - t (i+1)| ≤ ε := by
        have hg : t i - t (i+1) = -(2/(N:ℝ)) := by unfold t; push_cast; ring
        rw [hg,abs_neg,abs_of_pos (by positivity),div_le_iff₀ hn,mul_comm]
        exact ((div_lt_iff₀ hε).mp hN).le
      exact .step (fun _ h₁ => advance hε hk h₁ (h _ hi.le) (h _ hi) hd) ih
  refine .step (v := cone k (t 0)) ?_ (hc 0 (Nat.zero_le _))
  intro l bl w hw
  apply advance hε hk bl (h _ (Nat.zero_le _)) (h _ (Nat.zero_le _))
    (by simp [hε.le]) w
  intro y hy
  obtain ⟨x,hx,he⟩ := hw y hy
  refine ⟨x,hx,?_⟩
  rcases he with rfl|he
  · left
    funext j
    by_cases he : j.val = k+1
    · simp [cone,t,he,(bl hk.le).1 x hx |>.2.2 j (by omega)]
    norm_num [cone,t,he]
  exact .inr he

end Katznelson.Cubical
end
