module

public import PMix.CellCost
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # A uniform large sieve bound by iterating the derivative estimate -/
@[expose] public section
noncomputable section
open PMix.Tower Finset Filter
open scoped Topology
namespace PMix.Sampling

variable {G : ℕ} {S : Finset ℕ} {a : ℕ → ℂ}

def energy (G : ℕ) (S : Finset ℕ) (a : ℕ → ℂ) :=
    ∑ i ∈ range G, amp G i S a ^ 2

theorem energy_trivial (G : ℕ) (ha : ∀ j ∈ S, ‖a j‖ ≤ 1) :
    energy G S a ≤ (G:ℝ) * (S.card:ℝ)^2 := by
  have he (x : ℝ) : ‖poly S a x‖ ≤ S.card := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=S) (g:=fun _ ↦ (1:ℝ))
        (fun j hj ↦ show ‖a j * phase (x*j)‖ ≤ 1 by simpa [norm_mul] using ha j hj)
  unfold energy
  calc
    _ ≤ ∑ _ ∈ range G, (S.card:ℝ)^2 :=
      sum_le_sum fun i _ ↦ pow_le_pow_left₀ (amp_nonneg _ _ _ _) (he (peak G i S a)) _
    _ = _ := by simp

theorem energy_step (hg : 0 < G) (hs : ∀ i ∈ S, 16*i ≤ G) (ha : ∀ j ∈ S, ‖a j‖ ≤ 1) :
    energy G S a ≤ 2 * (G * (S.card:ℝ)) + 1/2 * energy G S (damp G a) := by
  have hd := discrete (S:=S) (G:=G) (fun i hi ↦ by have := hs i hi; omega) a
  have hl : ∑ i ∈ S, ‖a i‖^2 ≤ (S.card:ℝ) := by
    simpa using sum_le_sum (s:=S) (fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2)
  have he := sum_le_sum (s:=range G) (fun i _ ↦ cost hg i S a)
  simp only [sum_add_distrib,← mul_sum,node,hd] at he
  apply he.trans
  unfold energy
  gcongr

theorem iteration (hg : 0 < G) (hs : ∀ i ∈ S, 16*i ≤ G) (n : ℕ)
    (ha : ∀ j ∈ S, ‖a j‖ ≤ 1) :
    energy G S a ≤ 4 * (G * (S.card:ℝ)) + (1/2:ℝ)^n * (G * (S.card:ℝ)^2) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,one_mul]
    exact (energy_trivial G ha).trans (le_add_of_nonneg_left (by positivity))
  | succ n ih =>
    have hd := ih (a:=damp G a) fun i hi ↦ damp_le hg (hs i hi) (ha i hi)
    rw [pow_succ]
    linarith only [hd,energy_step hg hs ha]

theorem energy_le (hg : 0 < G) (hs : ∀ i ∈ S, 16*i ≤ G) (ha : ∀ j ∈ S, ‖a j‖ ≤ 1) :
    energy G S a ≤ 4 * (G * (S.card:ℝ)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (G * (S.card:ℝ)^2)
  have he := ht.const_add (4 * (G * (S.card:ℝ)))
  rw [zero_mul,add_zero] at he
  exact ge_of_tendsto' he (fun n ↦ iteration hg hs n ha)

end PMix.Sampling
