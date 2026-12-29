module
public import Katznelson.RouteAsk

/-! A bounded nondecreasing sequence with recurrent quadratic gains must vanish. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Routing

theorem vanishing (u : ℕ → ℝ) (k n : ℕ) (hp : ∀ t, 0 ≤ u t) (hb : ∀ t, u t ≤ 1)
    (h : ∀ t ≥ n, u t ≤ u (t+1))
    (he : ∀ t ≥ n, ask t = k → u (t+1)^2 ≤ 2*(u (t+1)-u t)) :
    ∀ t ≥ n, u t = 0 := by
  have mono (j : ℕ) (hj : n ≤ j) (l : ℕ) (hl : j ≤ l) : u j ≤ u l := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact ih.trans (h i (hj.trans hi))
  intro t ht
  by_contra hne
  have pos : 0 < u t ^ 2 / 2 := by have := lt_of_le_of_ne (hp t) (Ne.symm hne); positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (u t ^ 2 / 2))
  have aux (j : ℕ) : ∃ l ≥ t, (j:ℝ) * (u t ^ 2 / 2) ≤ u l := by
    induction j with
    | zero => exact ⟨t,le_rfl,by simpa using hp t⟩
    | succ j ih =>
      obtain ⟨r,hr,hu⟩ := ih
      obtain ⟨i,hi,hi'⟩ := repeats k r
      have hv := mono r (ht.trans hr) i hi
      have hw := mono t ht (i+1) (by omega)
      refine ⟨i+1,by omega,?_⟩
      rw [Nat.cast_succ]
      nlinarith [he i (by omega) hi',hp t]
  obtain ⟨l,_,hl⟩ := aux m
  exact (not_le_of_gt ((div_lt_iff₀ pos).mp hm)) (hl.trans (hb l))

end Katznelson.Eleven
end
