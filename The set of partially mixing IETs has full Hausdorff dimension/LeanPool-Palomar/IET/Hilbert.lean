module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Autocorrelations and weak convergence

Lean's complex inner product is linear in the second entry. Thus the
paper's autocorrelation is written with the iterated vector on the right.
Neither the equivalence nor the intertwining result requires surjectivity.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace IET

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- No nonzero vector has autocorrelation converging to zero. -/
def NoDecay (U : H →ₗᵢ[ℂ] H) : Prop :=
  ∀ f, Tendsto (fun n : ℕ => ⟪f, (U ^ n) f⟫_ℂ) atTop (𝓝 0) → f = 0

/-- The positive-limsup assertion, with time tending to positive infinity. -/
def PositiveLimsup (U : H →ₗᵢ[ℂ] H) : Prop :=
  ∀ f, f ≠ 0 → 0 < limsup (fun n : ℕ => ‖⟪f, (U ^ n) f⟫_ℂ‖) atTop

/-- The only vector whose forward orbit tends weakly to zero is zero. -/
def NoWeakDecay (U : H →ₗᵢ[ℂ] H) : Prop :=
  ∀ f, (∀ g, Tendsto (fun n : ℕ => ⟪g, (U ^ n) f⟫_ℂ) atTop (𝓝 0)) → f = 0

variable {U : H →ₗᵢ[ℂ] H}

theorem noDecay_iff_positiveLimsup : NoDecay U ↔ PositiveLimsup U := by
  constructor
  · intro h f hf
    by_contra! hn
    apply hf
    apply h f
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖⟪f, (U ^ n) f⟫_ℂ‖) :=
      ⟨‖f‖ * ‖f‖, eventually_map.mpr <| Eventually.of_forall fun n => by
        simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) f ((U ^ n) f)⟩
    exact tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le hb.isCoboundedUnder_ge (Eventually.of_forall fun _ => norm_nonneg _))
      hn hb ⟨0, eventually_map.mpr <| Eventually.of_forall fun n : ℕ => norm_nonneg ⟪f, (U ^ n) f⟫_ℂ⟩
  · intro h f hf
    by_contra hn
    have he := (tendsto_zero_iff_norm_tendsto_zero.mp hf).limsup_eq
    exact (ne_of_lt (h f hn)) he.symm

/-- If the diagonal coefficient tends to zero, then each orbit point can
also be used as a test vector: translating the time index by its exponent
allows the isometry on both sides of the inner product to cancel. -/
theorem orbit_test_of_decay {f : H}
    (h : Tendsto (fun n : ℕ => ⟪f, (U ^ n) f⟫_ℂ) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ => ⟪(U ^ k) f, (U ^ n) f⟫_ℂ) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  simpa only [Nat.add_comm _ k, pow_add, LinearIsometry.coe_mul, Function.comp_apply,
    LinearIsometry.inner_map_map] using h

variable [CompleteSpace H]

/-- Decay extends to all tests. The tests for which the coefficient tends
to zero form a closed subspace containing the entire orbit. Tests orthogonal
to this subspace annihilate every orbit point. -/
theorem weakDecay_of_decay {f : H}
    (h : Tendsto (fun n : ℕ => ⟪f, (U ^ n) f⟫_ℂ) atTop (𝓝 0)) (g : H) :
    Tendsto (fun n : ℕ => ⟪g, (U ^ n) f⟫_ℂ) atTop (𝓝 0) := by
  let P : H → Prop := fun y => Tendsto (fun n : ℕ => ⟪y, (U ^ n) f⟫_ℂ) atTop (𝓝 0)
  let K : Submodule ℂ H :=
    { carrier := {y | P y}
      zero_mem' := by simp [P]
      add_mem' := by
        intro x y hx hy
        change P x at hx
        change P y at hy
        simp only [P] at hx hy
        change P (x + y)
        simpa only [P, inner_add_left, add_zero] using hx.add hy
      smul_mem' := by
        intro c x hx
        change P x at hx
        simp only [P] at hx
        change P (c • x)
        simpa only [P, inner_smul_left, mul_zero] using hx.const_mul (starRingEnd ℂ c) }
  have he : Equicontinuous (fun (n : ℕ) (x : H) => ⟪x, (U ^ n) f⟫_ℂ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => r * ‖f‖) ?_ _ ?_
    · simpa only [zero_mul, id_eq] using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const ‖f‖
    · intro x y n
      rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left]
      simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (x - y) ((U ^ n) f)
  have hc : IsClosed (K : Set H) :=
    he.isClosed_setOfPred_tendsto (continuous_const (y := (0 : ℂ)))
  let : CompleteSpace K := hc.completeSpace_coe
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal g
  have hz' : ∀ n : ℕ, ⟪z, (U ^ n) f⟫_ℂ = 0 :=
    fun n => (K.mem_orthogonal' z).mp hz _ (orbit_test_of_decay h n)
  simp only [inner_add_left, hz', add_zero]
  exact hy

theorem noDecay_iff_noWeakDecay : NoDecay U ↔ NoWeakDecay U := by
  constructor
  · exact fun h f hf => h f (hf f)
  · exact fun h f hf => h f (weakDecay_of_decay hf)

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- A bounded intertwiner from a weakly stable isometry into a system with
no decaying autocorrelations must vanish. For strong mixing one takes the
source to be the mean-zero subspace. -/
theorem NoDecay.intertwiner_eq_zero (h : NoDecay U) {V : G →ₗᵢ[ℂ] G}
    (hV : ∀ x y, Tendsto (fun n : ℕ => ⟪y, (V ^ n) x⟫_ℂ) atTop (𝓝 0))
    (J : G →L[ℂ] H) (hJ : ∀ x, J (V x) = U (J x)) : J = 0 := by
  ext x
  have hpow : ∀ n : ℕ, J ((V ^ n) x) = (U ^ n) (J x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', LinearIsometry.coe_mul, Function.comp_apply, hJ, ih]
  apply h (J x)
  simpa only [J.adjoint_inner_left, hpow] using hV x (J.adjoint (J x))

end IET
