module

public import PMix.Conjugates
public import PMix.Escape
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Integral trace coordinates and their real embeddings (§3)

The tuple consists of the rounded coordinate `X_j` and negative powers of
the eigenvalue. Its integrality uses only integrality of the inverse
eigenvalue and of the right eigenvector. At the reciprocal embedding the
bound for `X_j` is exactly the input to the dominance argument. At the
other places we retain the individual growth rates for use in the product
bound; replacing every rate by the largest would obscure the choice of Q.
-/

@[expose] public section
noncomputable section

open Filter Finset
namespace PMix.Rounding

variable {d h : ℕ} {D : Matrix (Fin d) (Fin d) ℤ} {l a b : ℝ}
  {K : Type*} [Field K] {v : Fin d → K} {β : K}

theorem isIntegral_evalRow (hv : ∀ i, IsIntegral ℤ (v i)) (k : Fin d → ℤ) :
    IsIntegral ℤ (evalRow v k) :=
  IsIntegral.sum _ fun i _ ↦ (isIntegral_intCast (k i)).mul (hv i)

theorem isIntegral_traceVal (hv : ∀ i, IsIntegral ℤ (v i)) (hb : IsIntegral ℤ β⁻¹)
    (l x : ℝ) (j : ℕ) : IsIntegral ℤ (traceVal v β l x j) :=
  (hb.pow j).mul (isIntegral_evalRow hv _)

theorem isIntegral_powerTuple {y : K} (hy : IsIntegral ℤ y) (hb : IsIntegral ℤ β⁻¹)
    (t : Fin h → ℕ) (i : Fin (h+1)) : IsIntegral ℤ (powerTuple β y t i) := by
  cases i using Fin.cases with
  | zero => simpa only [powerTuple, Fin.cons_zero] using hy
  | succ i => simpa only [powerTuple, Fin.cons_succ] using hb.pow (t i)

theorem powerTuple_ne_zero {y : K} (hy : y ≠ 0) (β : K) (t : Fin h → ℕ) :
    powerTuple β y t ≠ 0 := by
  intro he
  exact hy (by simpa only [powerTuple, Fin.cons_zero, Pi.zero_apply] using congrFun he 0)

theorem traceVal_ne_zero (hv : ∀ k : Fin d → ℤ, k ≠ 0 → evalRow v k ≠ 0)
    (hb : β ≠ 0) {x : ℝ} {j : ℕ} (hk : nearest d l x j ≠ 0) :
    traceVal v β l x j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (inv_ne_zero hb)) (hv _ hk)

/-- The entry at the start of the gap is eventually nonzero even when
the frequency varies along the subsequence. Only its lower bound matters. -/
theorem eventually_traceVal_ne_zero (hd : 0 < d) (hl : 1 < l) (ha : 0 < a)
    (hv : ∀ k : Fin d → ℤ, k ≠ 0 → evalRow v k ≠ 0) (hb : β ≠ 0)
    {x : ℕ → ℝ} {u : ℕ → ℕ} (hx : ∀ᶠ m in atTop, a ≤ |x m|)
    (hu : Tendsto u atTop atTop) :
    ∀ᶠ m in atTop, traceVal v β l (x m) (u m) ≠ 0 := by
  obtain ⟨N, hN⟩ := uniform_nearest_ne_zero hd hl ha
  filter_upwards [hx, hu.eventually_ge_atTop N] with m hm hm'
  exact traceVal_ne_zero hv hb (hN _ hm' _ hm)

variable {F : Type*} [FunLike F K ℝ] [RingHomClass F K ℝ]

/-- The eigenvalue at the escape place is the reciprocal of the
reference multiplier, so all dependence on the frequency drops out. -/
theorem trace_reciprocal_map (σ : F) (he : Eigen D l) (hv : RightEigen D v β)
    (hl : 1 < l) (hσ : σ β = l⁻¹) (x : ℝ) (j : ℕ) :
    |σ (traceVal v β l x j)| ≤ (∑ i, (1/2 : ℝ) * |σ (v i)|) * l ^ j := by
  have hp : 0 < σ β := hσ.symm ▸ inv_pos.mpr (zero_lt_one.trans hl)
  have hn : σ β ≠ l := by
    rw [hσ]
    exact ((inv_lt_one_of_one_lt₀ hl).trans hl).ne
  simpa only [hσ, inv_inv, mul_comm (l ^ j)] using trace_small_map σ he hv hp hn x j

/-- Trace-specific escape from the finite union of exceptional subspaces. -/
theorem trace_escape_finite_submodules (σ : K →+* ℝ) (he : Eigen D l)
    (hv : RightEigen D v β) (hl : 1 < l) (hσ : σ β = l⁻¹)
    {x : ℕ → ℝ} {u : ℕ → ℕ} {t : ℕ → Fin h → ℕ}
    (hy : ∀ᶠ m in atTop, traceVal v β l (x m) (u m) ≠ 0)
    (hu : ∀ i, Tendsto (fun m ↦ t m i - u m) atTop atTop)
    (ht : ∀ i j, i < j → Tendsto (fun m ↦ t m j - t m i) atTop atTop)
    {S : Set (Submodule K (Fin (h+1) → K))} (hS : S.Finite)
    (hproper : ∀ W ∈ S, W ≠ ⊤) :
    ∀ᶠ m in atTop, ∀ W ∈ S, powerTuple β (traceVal v β l (x m) (u m)) (t m) ∉ W :=
  escape_finite_submodules σ hσ hl hy
    (.of_forall fun m ↦ trace_reciprocal_map σ he hv hl hσ (x m) (u m)) hu ht hS hproper

/-- A place-dependent constant, independent of the time and frequency. -/
def traceFactor (σ : F) (v : Fin d → K) (l b : ℝ) : ℝ :=
  max 1 (b * |∑ i, l^i.val * σ (v i)| + ∑ i, (1/2 : ℝ) * |σ (v i)|)

omit [Field K] [RingHomClass F K ℝ] in
theorem one_le_traceFactor (σ : F) (v : Fin d → K) (l b : ℝ) :
    1 ≤ traceFactor σ v l b := le_max_left _ _

/-- Keep the full decay at the distinguished place: the sum there
is evaluated at the *end* of the block, not at the initial gap. -/
theorem trace_map_decay (σ : F) (he : Eigen D l) (hv : RightEigen D v β)
    (hp : 0 < σ β) (hne : σ β ≠ l) (x b : ℝ) (j : ℕ) :
    |σ (traceVal v β l x j)| ≤ traceFactor σ v l b * (σ β)⁻¹ ^ j := by
  refine (trace_small_map σ he hv hp hne x j).trans ?_
  rw [mul_comm ((σ β)⁻¹ ^ j)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_pos.mpr hp).le _)
  unfold traceFactor
  rw [eigen_orthogonal he (hv.map σ) hne, abs_zero, mul_zero, zero_add]
  exact le_max_right _ _

/-- At every expanding place the rounded coordinate is bounded. At a
contracting place its growth factor is the inverse eigenvalue. -/
theorem trace_map_le (σ : F) (he : Eigen D l) (hv : RightEigen D v β)
    (hl : 1 < l) (hp : 0 < σ β) {x : ℝ} (hx : |x| ≤ b) (j : ℕ) :
    |σ (traceVal v β l x j)| ≤ traceFactor σ v l b * (max 1 (σ β)⁻¹) ^ j := by
  rcases le_or_gt 1 (σ β) with hb | hb
  · refine (trace_bounded_map σ he hv hb hx j).trans ?_
    rw [max_eq_left (inv_le_one_of_one_le₀ hb), one_pow, mul_one]
    exact le_max_right _ _
  · refine (trace_map_decay σ he hv hp (hb.trans hl).ne x b j).trans ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_pos.mpr hp).le (le_max_right _ _) _)
      (zero_le_one.trans (one_le_traceFactor ..))

/-- Every coordinate of a power tuple with exponents at most N obeys
the same growth bound at the given place. -/
theorem powerTuple_trace_map_le (σ : F) (he : Eigen D l) (hv : RightEigen D v β)
    (hl : 1 < l) (hp : 0 < σ β) {x : ℝ} (hx : |x| ≤ b)
    {j N : ℕ} (hj : j ≤ N) {t : Fin h → ℕ} (ht : ∀ i, t i ≤ N) (i : Fin (h+1)) :
    |σ (powerTuple β (traceVal v β l x j) t i)| ≤
      traceFactor σ v l b * (max 1 (σ β)⁻¹) ^ N := by
  have hC := one_le_traceFactor σ v l b
  have hM : 1 ≤ max 1 (σ β)⁻¹ := le_max_left _ _
  cases i using Fin.cases with
  | zero =>
    rw [powerTuple, Fin.cons_zero]
    exact (trace_map_le σ he hv hl hp hx _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hj) (zero_le_one.trans hC))
  | succ i =>
    rw [powerTuple, Fin.cons_succ, map_pow, map_inv₀,
      abs_of_pos (pow_pos (inv_pos.mpr hp) _)]
    refine (pow_le_pow_left₀ (inv_pos.mpr hp).le (le_max_right 1 _) _).trans ?_
    exact (pow_le_pow_right₀ hM (ht i)).trans
      (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hM) _) hC)

theorem powerTuple_trace_sup_le (σ : F) (he : Eigen D l) (hv : RightEigen D v β)
    (hl : 1 < l) (hp : 0 < σ β) {x : ℝ} (hx : |x| ≤ b)
    {j N : ℕ} (hj : j ≤ N) {t : Fin h → ℕ} (ht : ∀ i, t i ≤ N) :
    max 1 (⨆ i, |σ (powerTuple β (traceVal v β l x j) t i)|) ≤
      traceFactor σ v l b * (max 1 (σ β)⁻¹) ^ N :=
  max_le (one_le_mul_of_one_le_of_one_le (one_le_traceFactor ..)
    (one_le_pow₀ (le_max_left _ _))) (ciSup_le (powerTuple_trace_map_le σ he hv hl hp hx hj ht))

variable {ι : Type*}

/-- Product over the places other than the distinguished one. The finite
index set may be arbitrary, e.g. the complement of a chosen real place. -/
theorem trace_prod_le (S : Finset ι) (σ : ι → F) (he : Eigen D l)
    (hv : RightEigen D v β) (hl : 1 < l) (hp : ∀ s ∈ S, 0 < σ s β)
    {x : ℝ} (hx : |x| ≤ b) (j : ℕ) :
    (∏ s ∈ S, |σ s (traceVal v β l x j)|) ≤
      (∏ s ∈ S, traceFactor (σ s) v l b) * (∏ s ∈ S, max 1 (σ s β)⁻¹) ^ j := by
  rw [← prod_pow, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s hs ↦
    trace_map_le (σ s) he hv hl (hp s hs) hx j

/-- Upper bound for the enlarged archimedean height on a totally real
family of places. -/
theorem powerTuple_trace_prod_le (S : Finset ι) (σ : ι → F) (he : Eigen D l)
    (hv : RightEigen D v β) (hl : 1 < l) (hp : ∀ s ∈ S, 0 < σ s β)
    {x : ℝ} (hx : |x| ≤ b) {j N : ℕ} (hj : j ≤ N)
    {t : Fin h → ℕ} (ht : ∀ i, t i ≤ N) :
    (∏ s ∈ S, max 1 (⨆ i, |σ s (powerTuple β (traceVal v β l x j) t i)|)) ≤
      (∏ s ∈ S, traceFactor (σ s) v l b) * (∏ s ∈ S, max 1 (σ s β)⁻¹) ^ N := by
  rw [← prod_pow, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) fun s hs ↦
    powerTuple_trace_sup_le (σ s) he hv hl (hp s hs) hx hj ht

/-- The product estimate with a single changed first coordinate.
For the sparse sequence use `j = m'`, `M = 2*m`, and `N = Q*m`.
The factors `max 1 (σ s β)⁻¹` have product L* in the reciprocal case. -/
theorem trace_prod_switch_le [DecidableEq ι] (S : Finset ι) (σ : ι → F)
    (he : Eigen D l) (hv : RightEigen D v β) (hl : 1 < l)
    (hp : ∀ s ∈ S, 0 < σ s β) {s₀ : ι} (hs₀ : s₀ ∈ S)
    (hb : 1 ≤ σ s₀ β) (hne : σ s₀ β ≠ l) {x : ℝ} (hx : |x| ≤ b)
    {j M : ℕ} (hj : j ≤ M) (N : ℕ) :
    (∏ s ∈ S, |σ s (traceVal v β l x (if s = s₀ then N else j))|) ≤
      (∏ s ∈ S, traceFactor (σ s) v l b) * (∏ s ∈ S, max 1 (σ s β)⁻¹) ^ M *
        (σ s₀ β)⁻¹ ^ N := by
  calc
    _ ≤ ∏ s ∈ S, traceFactor (σ s) v l b * (max 1 (σ s β)⁻¹) ^ M *
        (if s = s₀ then (σ s₀ β)⁻¹ ^ N else 1) := by
      refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s hs ↦ ?_
      by_cases h : s = s₀
      · subst s
        rw [ite_eq_left rfl, ite_eq_left rfl, max_eq_left (inv_le_one_of_one_le₀ hb), one_pow, mul_one]
        exact trace_map_decay (σ s₀) he hv (hp _ hs₀) hne x b N
      · rw [ite_eq_right h, ite_eq_right h, mul_one]
        exact (trace_map_le (σ s) he hv hl (hp _ hs) hx _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hj)
            (zero_le_one.trans (one_le_traceFactor ..)))
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow, prod_ite_eq', ite_eq_left hs₀]

end PMix.Rounding
