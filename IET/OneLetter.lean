module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The one-letter obstruction

An asymptotically decorrelating vector cannot admit common partial returns on a
piece carrying a fixed positive fraction of its mass. The times in the finite
sums below are indexed from zero.
-/

@[expose] public section

open Filter Finset
open scoped InnerProductSpace Topology

namespace IET.OneLetter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : H →ₗᵢ[ℂ] H} {f : H} {h : ℕ → ℕ}

/-- Correlations between distinct fixed multiples of any escaping sequence
of times tend to zero. -/
theorem off_diagonal
    (hf : Tendsto (fun n : ℕ => ⟪f, (U ^ n) f⟫_ℂ) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop) {i j : ℕ} (hij : i < j) :
    Tendsto (fun n => ⟪(U ^ (i * h n)) f, (U ^ (j * h n)) f⟫_ℂ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (j - i) * h n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hij)) hh
  refine (hf.comp ht).congr' (Eventually.of_forall fun n => ?_)
  change ⟪f, (U ^ ((j - i) * h n)) f⟫_ℂ = ⟪(U ^ (i * h n)) f, (U ^ (j * h n)) f⟫_ℂ
  rw [show j * h n = i * h n + (j - i) * h n by
    rw [← Nat.add_mul, Nat.add_sub_of_le hij.le], pow_add]
  exact ((U ^ (i * h n)).inner_map_map f ((U ^ ((j - i) * h n)) f)).symm

/-- The asymptotic squared norm of the *unnormalized* sum is exactly the
sum of its diagonal contributions. -/
theorem sum_energy
    (hf : Tendsto (fun n : ℕ => ⟪f, (U ^ n) f⟫_ℂ) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop) (K : ℕ) :
    Tendsto (fun n => ‖∑ i ∈ range K, (U ^ (i * h n)) f‖ ^ 2) atTop
      (𝓝 (K * ‖f‖ ^ 2)) := by
  let a (i j n : ℕ) := ⟪(U ^ (i * h n)) f, (U ^ (j * h n)) f⟫_ℂ
  have hterm (i j : ℕ) : Tendsto (a i j) atTop (𝓝 (if i = j then ⟪f, f⟫_ℂ else 0)) := by
    rcases lt_trichotomy i j with lt | eq | gt
    · rw [ite_eq_right lt.ne]
      exact off_diagonal hf hh lt
    · subst j
      simp only [a, LinearIsometry.inner_map_map, ite_true]
      exact tendsto_const_nhds
    · rw [ite_eq_right gt.ne']
      simpa [Function.comp_def, a, inner_conj_symm] using
        (continuous_star.tendsto (0 : ℂ)).comp (off_diagonal hf hh gt)
  have hs : Tendsto (fun n => ∑ i ∈ range K, ∑ j ∈ range K, a i j n) atTop
      (𝓝 (∑ i ∈ range K, ∑ j ∈ range K, if i = j then ⟪f, f⟫_ℂ else 0)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm i j
  have he : Tendsto (fun n => ⟪∑ i ∈ range K, (U ^ (i * h n)) f,
      ∑ j ∈ range K, (U ^ (j * h n)) f⟫_ℂ) atTop (𝓝 (K * ⟪f, f⟫_ℂ)) := by
    simp_rw [sum_inner, inner_sum]
    simpa +contextual [a, nsmul_eq_mul] using hs
  simpa [Function.comp_def, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
    (Complex.continuous_re.tendsto _).comp he

/-- A decorrelating vector has asymptotically zero mass on any common
partial return piece. Neither the mass nor the error needs a prescribed rate. -/
theorem mass_tendsto_zero
    (hf : Tendsto (fun n : ℕ => ⟪f, (U ^ n) f⟫_ℂ) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop) (R : ℕ → H →L[ℂ] H)
    (hc : ∀ n g, ‖R n g‖ ≤ ‖g‖)
    (hr : ∀ i : ℕ, Tendsto (fun n => R n ((U ^ (i * h n)) f - f)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖R n f‖) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (‖f‖ ^ 2 / ε ^ 2)
  have hpos : 0 < (K : ℝ) := lt_of_le_of_lt (by positivity) hK
  have hlt : Real.sqrt (K * ‖f‖ ^ 2) < K * ε := by
    rw [Real.sqrt_lt' (by positivity)]
    have ha := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hK) hpos
    nlinarith
  let S (n : ℕ) := ∑ i ∈ range K, (U ^ (i * h n)) f
  have hsum : Tendsto (fun n => ‖S n‖) atTop (𝓝 (Real.sqrt (K * ‖f‖ ^ 2))) := by
    simpa [S] using (sum_energy hf hh K).sqrt
  have herr : Tendsto (fun n => R n (S n) - K • R n f) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun n => ∑ i ∈ range K, R n ((U ^ (i * h n)) f - f)) atTop
        (𝓝 (∑ _i ∈ range K, (0 : H))) := tendsto_finsetSum _ fun i _ => hr i
    simpa [S, map_sum, map_sub, sum_sub_distrib] using h₀
  filter_upwards [(hsum.add (tendsto_zero_iff_norm_tendsto_zero.mp herr)).eventually
    (gt_mem_nhds (show Real.sqrt (K * ‖f‖ ^ 2) + 0 < K * ε by simpa using hlt))] with n hn
  rw [dist_zero_right, norm_norm]
  apply lt_of_mul_lt_mul_left _ hpos.le
  calc
    (K : ℝ) * ‖R n f‖ = ‖K • R n f‖ := by rw [RCLike.norm_nsmul (K := ℂ), nsmul_eq_mul]
    _ ≤ ‖R n (S n)‖ + ‖R n (S n) - K • R n f‖ := norm_le_norm_add_norm_sub _ _
    _ ≤ ‖S n‖ + ‖R n (S n) - K • R n f‖ := add_le_add_left (hc _ _) _
    _ < K * ε := hn

end IET.OneLetter
