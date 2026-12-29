module

public import RankOne.Haar
public import RankOne.Change

/-!
# Build the spectral vectors in a common copy of L²

At step n use a single unimodular multiplier for every earlier tower.
This leaves mixed inner products unchanged. Consecutive vectors then
differ in norm by the change in absolute value estimated previously.
Completeness gives one limit vector for each tower.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace Recipe

variable (R : Recipe)

/-- All the bases at once are compared with Fourier functions.
They must be rotated by the *same* unimodular function at level n. -/
def gauge : ℕ → Wave
  | 0 => 1
  | n+1 => fun x ↦ gauge n x * phaseBack (R.P n x)

lemma gauge_norm (n : ℕ) (x : T) : ‖R.gauge n x‖ = 1 := by
  induction n with
  | zero => simp [gauge]
  | succ n ih => simp [gauge,ih]

lemma gauge_meas (n : ℕ) : Measurable (R.gauge n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.mul (phaseBack_meas.comp (R.P_band n).cont.measurable)

lemma W_cont (s n : ℕ) : Continuous (R.W s n) := by
  by_cases h : s ≤ n
  · exact (R.W_band h).cont
  · have he : R.Q s n = 1 := by simp [Q,Finset.Ico_eq_empty_of_le (le_of_not_ge h)]
    simpa [W,he] using diff_cont

def approx (s n : ℕ) : K :=
  (mem_unit_mul (R.gauge_meas n) (R.gauge_norm n)
    ((R.W_cont s n).memLp_of_hasCompactSupport (.of_compactSpace _))).toLp _

lemma approx_ae (s n : ℕ) :
    R.approx s n =ᵐ[haar] fun x ↦ R.gauge n x * R.W s n x := MemLp.coeFn_toLp _

lemma approx_mult_ae (s n : ℕ) (k : ℤ) :
    mode k (R.approx s n) =ᵐ[haar] fun x ↦ R.gauge n x * (char k * R.W s n) x := by
  filter_upwards [coe_mode k (R.approx s n),R.approx_ae s n] with x hx hy
  rw [hx,hy,Pi.mul_apply,mul_left_comm]

lemma approx_pair (s t n : ℕ) (i j : ℤ) :
    ⟪mode i (R.approx s n),mode j (R.approx t n)⟫_ℂ =
      pair (char i * R.W s n) (char j * R.W t n) := by
  rw [lp_pair (R.approx_mult_ae s n i) (R.approx_mult_ae t n j)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_mul,mul_mul_mul_comm,Complex.conj_mul',R.gauge_norm,Complex.ofReal_one,one_pow,one_mul]

theorem dist_step {s n : ℕ} (hs : s ≤ n) : dist (R.approx s n) (R.approx s (n+1)) ≤ 3*rate n := by
  rw [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (rate_pos n).le)).mp
  apply le_trans _ (R.change_mass hs)
  apply le_of_eq
  apply lp_mass_of_ae
  filter_upwards [Lp.coeFn_sub (R.approx s n) (R.approx s (n+1)),
    R.approx_ae s n,R.approx_ae s (n+1)] with x hx h1 h2
  rw [hx,Pi.sub_apply,h1,h2,R.W_next hs,Pi.mul_apply,gauge]
  have he : R.gauge n x * R.W s n x -
      R.gauge n x * phaseBack (R.P n x) * (R.P n x * R.W s n x) =
      R.gauge n x * changeWave (R.W s n) (R.P n) x := by
    rw [changeWave,← phaseBack_mul]
    ring
  rw [he,norm_mul,R.gauge_norm,one_mul]

lemma dist_geom (s n : ℕ) :
    dist (R.approx s (n+s)) (R.approx s (n+1+s)) ≤ (3*rate s)*(1/2 : ℝ)^n := by
  rw [show n+1+s = n+s+1 by omega]
  apply (R.dist_step (s:=s) (n:=n+s) (by omega)).trans
  simp only [rate,pow_add]
  exact le_of_eq (by ring)

theorem limit_exists (s : ℕ) : ∃ f : K, Tendsto (R.approx s) atTop (𝓝 f) := by
  have hc := cauchySeq_of_le_geometric (1/2) (3*rate s) (f := fun n ↦ R.approx s (n+s))
    (by norm_num) (R.dist_geom s)
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨f,(tendsto_add_atTop_iff_nat s).mp hf⟩

def target (s : ℕ) : K := Classical.choose (R.limit_exists s)

theorem to_target (s : ℕ) : Tendsto (R.approx s) atTop (𝓝 (R.target s)) :=
  Classical.choose_spec (R.limit_exists s)

theorem dist_target (s : ℕ) : dist (R.approx s s) (R.target s) ≤ 6*rate s := by
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) (3*rate s)
    (f := fun n ↦ R.approx s (n+s)) (by norm_num) (R.dist_geom s)
    ((tendsto_add_atTop_iff_nat s).mpr (R.to_target s))
  rw [zero_add] at h
  exact h.trans_eq (by ring)

lemma target_pair (s t : ℕ) (i j : ℤ) :
    Tendsto (fun n ↦ pair (char i * R.W s n) (char j * R.W t n))
      atTop (𝓝 ⟪mode i (R.target s),mode j (R.target t)⟫_ℂ) := by
  simp_rw [← R.approx_pair]
  exact (((mode i).continuous.tendsto _).comp (R.to_target s)).inner
    (((mode j).continuous.tendsto _).comp (R.to_target t))

end Recipe
end RankOne
