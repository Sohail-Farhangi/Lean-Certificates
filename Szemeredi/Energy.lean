module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set

namespace Szemeredi.Walk

variable {G : Type*} [Group G]

/-- Twice a linear statistic minus a Gram quadratic form. -/
def energy (v : G → ℝ) (K : G → G → ℝ) {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) :=
  2 * ∑ i, t i * v (a i) - ∑ i, ∑ j, t i * t j * K (a i) (a j)

private lemma energy_shift {v : G → ℝ} {K : G → G → ℝ} {F : Finset G}
    (hv : ∀ g, ∑ h ∈ F, v (g*h) = F.card * v g)
    (hK : ∀ a b, ∀ h ∈ F, K (a*h) (b*h) = K a b)
    {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) :
    ∑ h ∈ F, energy v K (fun i => a i * h) t = F.card * energy v K a t := by
  unfold energy
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hv]
  have hz : ∑ h ∈ F, (∑ i, ∑ j, t i * t j * K (a i * h) (a j * h)) =
      F.card * (∑ i, ∑ j, t i * t j * K (a i) (a j)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun h hh => by simp only [hK _ _ h hh]
  rw [hz, mul_sub, mul_left_comm (F.card : ℝ)]
  simp only [Finset.mul_sum, mul_left_comm (t _) (F.card : ℝ)]

omit [Group G] in
private lemma energy_cons {v : G → ℝ} {K : G → G → ℝ}
    {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) (g : G) (b : ℝ) :
    energy v K (Fin.cons g a) (Fin.cons b t) =
      energy v K a t + 2 * b * v g - b*b * K g g -
      (∑ j, b * t j * K g (a j)) - ∑ i, t i * b * K (a i) g := by
  simp only [energy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
  ring

/-- A stationary coefficient dominated by a right-invariant Gram form is invariant.
The variational proof uses only finite sums and needs no completion of the Gram space. -/
theorem stationary_coefficient {v : G → ℝ} {K : G → G → ℝ} {F : Finset G}
    (hv : ∀ g, ∑ h ∈ F, v (g*h) = F.card * v g)
    (hK : ∀ a b, ∀ h ∈ F, K (a*h) (b*h) = K a b)
    (hdiag : ∀ a, K a a ≤ 1)
    (hbound : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ), energy v K a t ≤ 1)
    (g : G) (h : G) (hh : h ∈ F) : v (g * h) = v g := by
  let A := {s : ℝ | ∃ n : ℕ, ∃ a : Fin n → G, ∃ t : Fin n → ℝ, energy v K a t = s}
  have hn : A.Nonempty := ⟨_, 0, Fin.elim0, Fin.elim0, rfl⟩
  have hb : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, a, t, rfl⟩
    exact hbound a t
  let B := sSup A
  have hmax : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ), energy v K a t ≤ B :=
    fun {n} a t => le_csSup hb ⟨n, a, t, rfl⟩
  let b := (v (g*h) - v g) / 2
  have hm : B ≤ B - 2 * b^2 / (F.card + 1) := by
    refine csSup_le hn ?_
    rintro _ ⟨n, a, t, rfl⟩
    let a' := fun i => a i * h
    have hs : B - energy v K a' t ≤ F.card * (B - energy v K a t) := by
      have h₁ := Finset.single_le_sum (s := F) (f := fun w => B - energy v K (fun i => a i * w) t)
        (fun w _ => sub_nonneg.mpr (hmax _ _)) hh
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, energy_shift hv hK, ← mul_sub] at h₁
      exact h₁
    have h₁ := hmax (Fin.cons g a) (Fin.cons (-b) t)
    have h₂ := hmax (Fin.cons (g*h) a') (Fin.cons b t)
    rw [energy_cons] at h₁ h₂
    have ha₁ : ∀ j, K (g*h) (a' j) = K g (a j) := fun j => hK g (a j) h hh
    have ha₂ : ∀ i, K (a' i) (g*h) = K (a i) g := fun i => hK (a i) g h hh
    simp only [ha₁, ha₂, hK g g h hh] at h₂
    simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at h₁
    have he : 2 * b^2 ≤ (B - energy v K a t) + (B - energy v K a' t) := by
      have hd := mul_le_mul_of_nonneg_left (hdiag g) (sq_nonneg b)
      have heq : v (g*h) = v g + 2 * b := by unfold b; ring
      rw [heq] at h₂
      linarith only [h₁, h₂, hd]
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < (F.card : ℝ) + 1)]
    linarith only [he, hs]
  have he : 2 * b^2 / (F.card + 1) ≤ 0 := by linarith
  by_contra hne
  have hb' : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  exact (not_lt.mpr he) (by positivity)

end Szemeredi.Walk
