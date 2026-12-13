module

public import Szemeredi.AppendixSlots

/-! # Product distributions of finite seed colours -/
@[expose] public section
noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace Szemeredi.Simplex

variable {J : Type*} [Fintype J] [DecidableEq J]
  {C : J → Type*} [∀ j, Fintype (C j)]

def mass (p : ∀ j, C j → ℝ) (f : (∀ j, C j) → ℝ) :=
  ∑ x, (∏ j, p j (x j)) * f x

def freeze (p : ∀ j, C j → ℝ) (S : Set J) (z : ∀ j, C j) (j : J) (v : C j) : ℝ := by
  classical
  exact if j ∈ S then flag (z j = v) else p j v

omit [DecidableEq J] [∀ j, Fintype (C j)] in
theorem flag_pi (x y : ∀ j, C j) :
    flag (x = y) = ∏ j, flag (x j = y j) := by
  by_cases h : x = y
  · subst y
    simp [flag]
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
  rw [flag_false h]
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (flag_false hi)).symm

theorem mass_limit {p : ∀ j, C j → ℝ} {q : ℕ → ∀ j, C j → ℝ}
    (h : ∀ j c, Tendsto (fun n => q n j c) atTop (𝓝 (p j c))) (f : (∀ j, C j) → ℝ) :
    Tendsto (fun n => mass (q n) f) atTop (𝓝 (mass p f)) :=
  tendsto_finsetSum _ fun x _ =>
    (tendsto_finsetProd _ fun j _ => h j (x j)).mul_const (f x)

theorem frozen_limit {p : ∀ j, C j → ℝ} {q : ℕ → ∀ j, C j → ℝ}
    (h : ∀ j c, Tendsto (fun n => q n j c) atTop (𝓝 (p j c))) (f : (∀ j, C j) → ℝ)
    (S : Set J) (z : ∀ j, C j) :
    Tendsto (fun n => mass (freeze (q n) S z) f) atTop (𝓝 (mass (freeze p S z) f)) := by
  apply mass_limit
  intro j v
  by_cases hj : j ∈ S
  · simp only [freeze,hj,↓reduceIte]
    exact tendsto_const_nhds
  simpa only [freeze,hj,↓reduceIte] using h j v

variable {V : Type*} [Fintype V]

omit [∀ j, Fintype (C j)] in
theorem frequency_product (f : ∀ j, V → C j) (x : ∀ j, C j) :
    (𝔼 v : J → V, flag ((fun j => f j (v j)) = x)) = ∏ j, frequency (f j) (x j) := by
  simp_rw [flag_pi (C := C) _ x,frequency,Fintype.expect_eq_sum_div_card]
  rw [Fintype.card_fun,Nat.cast_pow,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.prod_sum]

theorem frequency_eval (f : ∀ j, V → C j) (g : (∀ j, C j) → ℝ) :
    (𝔼 v : J → V, g (fun j => f j (v j))) = mass (fun j => frequency (f j)) g := by
  calc
    _ = 𝔼 v : J → V, ∑ x, flag ((fun j => f j (v j)) = x) * g x :=
      Finset.expect_congr rfl fun _ _ => (flag_sum _ _).symm
    _ = _ := by
      rw [Finset.expect_sum_comm]
      simp_rw [← Finset.expect_mul,frequency_product]
      rfl

theorem frozen_eval [Nonempty V] (f : ∀ j, V → C j) (g : (∀ j, C j) → ℝ)
    (S : Set J) [DecidablePred (· ∈ S)] (z : ∀ j, C j) :
    (𝔼 v : J → V, g (fun j => if j ∈ S then z j else f j (v j))) =
      mass (freeze (fun j => frequency (f j)) S z) g := by
  rw [frequency_eval (C := C) (fun j v => if j ∈ S then z j else f j v) g]
  congr 1
  funext j c
  by_cases hj : j ∈ S
  · simp [frequency,freeze,hj]
  simp [freeze,hj]

end Szemeredi.Simplex
