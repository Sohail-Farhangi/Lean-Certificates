module

public import IET.BoundaryCount
public import Mixing.FourierUniqueness
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Fourier inversion of the finite boundary identity
Only integrable densities are used. Their almost-everywhere equality is tested by
approximating indicators in L¹ for the weighted measure with density the absolute error.
-/

@[expose] public section

noncomputable section

namespace IET.Boundary

open MeasureTheory Mixing Finset
open scoped ENNReal

variable {G : Type*} [CommGroup G] [Countable G]

omit [Countable G] in
theorem integrable_test {μ : Measure (DiscreteDual G)} {f : DiscreteDual G → ℂ}
    (hf : Integrable f μ) (p : C(DiscreteDual G, ℂ)) :
    Integrable (fun χ ↦ f χ * p χ) μ :=
  hf.mul_bdd p.continuous.aestronglyMeasurable (.of_forall fun χ ↦ p.norm_coe_le_norm χ)

/-- Fourier uniqueness for complex integrable functions on a compact dual. -/
theorem fourier_unique_zero {μ : Measure (DiscreteDual G)} {f : DiscreteDual G → ℂ}
    (hf : Integrable f μ) (h : ∀ g : G, (∫ χ, f χ * dualCharacters g χ ∂μ) = 0) :
    f =ᵐ[μ] 0 := by
  have hpz : ∀ p ∈ Submodule.span ℂ (Set.range dualCharacters),
      (∫ χ, f χ * p χ ∂μ) = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨k,rfl⟩ := hp
      exact h k
    | zero => simp
    | add p q _ _ hp hq =>
      simp only [ContinuousMap.add_apply, mul_add, integral_add (integrable_test hf p)
        (integrable_test hf q), hp, hq, add_zero]
    | smul c p _ hp =>
      simp only [ContinuousMap.smul_apply, mul_smul_comm, integral_smul, hp, smul_zero]
  let ν := μ.withDensity (fun χ ↦ ENNReal.ofReal ‖f χ‖)
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hf.norm.2
  have hd := (ContinuousMap.toLp_denseRange (p := 1) ℂ ν ℂ ENNReal.one_ne_top).comp
    (denseRange_dualCharacterSpan (G := G)).denseRange_val (ContinuousMap.toLp 1 ν ℂ).continuous
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  let w := s.indicator (fun _ ↦ (1 : ℂ))
  have hw : Integrable w ν := (integrable_const _).indicator hs
  have hi : (fun χ ↦ f χ * w χ) = s.indicator f := by
    ext χ
    by_cases hχ : χ ∈ s <;> simp [w, hχ]
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε hε
  rw [zero_add]
  obtain ⟨⟨p, hp⟩, he⟩ := Metric.denseRange_iff.mp hd (hw.toL1 w) _ hε
  change dist (hw.toL1 w) (ContinuousMap.toLp 1 ν ℂ p) < ε at he
  rw [dist_eq_norm, L1.norm_eq_integral_norm] at he
  have herr : (∫ χ, ‖w χ - p χ‖ ∂ν) < ε := by
    refine lt_of_eq_of_lt (integral_congr_ae ?_) he
    filter_upwards [Lp.coeFn_sub (hw.toL1 w) (ContinuousMap.toLp 1 ν ℂ p),
      hw.coeFn_toL1, ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) ν p] with χ hχ h₁ h₂
    rw [hχ, Pi.sub_apply, h₁, h₂]
  unfold ν at herr
  rw [integral_withDensity_eq_integral_toReal_smul₀
    hf.norm.aemeasurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at herr
  have hi' : Integrable (fun χ ↦ f χ * w χ) μ := hi.symm ▸ hf.indicator hs
  rw [← integral_indicator hs, ← hi, ← sub_zero (∫ χ, f χ * w χ ∂μ), ← hpz p hp,
    ← integral_sub hi' (integrable_test hf p)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) (lt_of_eq_of_lt
    (integral_congr_ae ?_) herr)
  exact .of_forall fun χ ↦ by
    dsimp only
    rw [← mul_sub, norm_mul, ENNReal.toReal_ofReal (norm_nonneg _), smul_eq_mul]

variable {Γ Δ M : Type*} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup M] [Module ℂ M]

/-- The phase space associated with the projected lattice. -/
abbrev Phase (Γ : Type*) [AddCommGroup Γ] := DiscreteDual (Multiplicative Γ)

def wave (u : Γ) : C(Phase Γ, ℂ) := dualCharacters (Multiplicative.ofAdd u)

theorem wave_add (u v : Γ) (χ : Phase Γ) : wave (u+v) χ = wave u χ * wave v χ := by
  unfold wave
  rw [ofAdd_add, map_mul]
  rfl

def coefficient (μ : Measure (Phase Γ)) (f : Phase Γ → ℂ) (u : Γ) : ℂ :=
  ∫ χ, f χ * wave (-u) χ ∂μ

theorem unique [Countable Γ] {μ : Measure (Phase Γ)} {f g : Phase Γ → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ u, coefficient μ f u = coefficient μ g u) : f =ᵐ[μ] g := by
  have hfg : (f-g) =ᵐ[μ] 0 := by
    let : Countable (Multiplicative Γ) := Multiplicative.toAdd.injective.countable
    apply fourier_unique_zero (hf.sub hg)
    intro u
    have hu := he (-u.toAdd)
    rw [coefficient, coefficient, neg_neg] at hu
    simp only [Pi.sub_apply, sub_mul, integral_sub (integrable_test hf _)
      (integrable_test hg _), sub_eq_zero]
    exact hu
  exact hfg.mono fun χ hχ ↦ sub_eq_zero.mp hχ

/-- Laurent pairing after specializing the twists. For the scalar side set J to be
the identity on ℂ at every character. -/
def expand (π : Δ →+ Γ) (w : Δ → ℂ) (J : Phase Γ → M →ₗ[ℂ] ℂ)
    (P : Δ → M) (χ : Phase Γ) : ℂ :=
  ∑ᶠ v, w v * (J χ (P v) * wave (π v) χ)

theorem expand_as_sum (π : Δ →+ Γ) (w : Δ → ℂ) (J : Phase Γ → M →ₗ[ℂ] ℂ)
    (P : Δ → M) (hp : (Function.support P).Finite) (χ : Phase Γ) :
    expand π w J P χ = ∑ v ∈ hp.toFinset, w v * (J χ (P v) * wave (π v) χ) := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  apply hp.mem_toFinset.mpr
  intro hz
  apply hv
  change P v = 0 at hz
  simp [hz]

theorem expand_integrable {μ : Measure (Phase Γ)} (π : Δ →+ Γ) (w : Δ → ℂ)
    (J : Phase Γ → M →ₗ[ℂ] ℂ) (hJ : ∀ m, Integrable (fun χ ↦ J χ m) μ)
    (P : Δ → M) (hp : (Function.support P).Finite) :
    Integrable (expand π w J P) μ := by
  rw [funext (expand_as_sum π w J P hp)]
  exact integrable_finsetSum _ fun v _ ↦
    (integrable_test (hJ (P v)) (wave (π v))).const_mul (w v)

theorem coefficient_expand {μ : Measure (Phase Γ)} (π : Δ →+ Γ) (w : Δ → ℂ)
    (J : Phase Γ → M →ₗ[ℂ] ℂ) (hJ : ∀ m, Integrable (fun χ ↦ J χ m) μ)
    (j : Γ → M →ₗ[ℂ] ℂ) (hj : ∀ u m, coefficient μ (fun χ ↦ J χ m) u = j u m)
    (P : Δ → M) (hp : (Function.support P).Finite) (u : Γ) :
    coefficient μ (expand π w J P) u = pair π w j P u := by
  have hpair : pair π w j P u = ∑ v ∈ hp.toFinset, w v * j (u - π v) (P v) := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    apply hp.mem_toFinset.mpr
    intro hz
    apply hv
    change P v = 0 at hz
    simp [hz]
  rw [hpair, funext (expand_as_sum π w J P hp), coefficient]
  simp only [sum_mul]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro v _
    rw [← hj, coefficient, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun χ ↦ by
      dsimp only
      rw [neg_sub, sub_eq_add_neg, wave_add, mul_assoc, mul_assoc]
  · intro v _
    exact integrable_test ((integrable_test (hJ (P v)) (wave (π v))).const_mul (w v))
      (wave (-u))

/-- Scalar coefficients on the Haar fibre. A nonzero frequency is detected by an
explicit phase because the time homomorphism is injective on the quotient lattice. -/
theorem scalar_coefficient [DecidableEq Γ] (μ : Measure (Phase Γ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (r : Γ →+ ℝ) (hr : Function.Injective r) (u : Γ) (c : ℂ) :
    coefficient μ (fun _ ↦ c) u = c * (if u = 0 then 1 else 0) := by
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  let _ : DiscreteTopology (Multiplicative Γ) := ⟨rfl⟩
  rw [coefficient, integral_const_mul]
  congr 1
  by_cases hu : u = 0
  · subst u
    simp [wave, ofAdd_zero]
  simp only [hu, ite_false]
  have hn : r (-u) ≠ 0 := fun h ↦ hu (neg_eq_zero.mp (hr (h.trans (map_zero r).symm)))
  let a := Real.pi / r (-u)
  let φ : Multiplicative Γ →* Circle :=
    { toFun := fun g ↦ Circle.exp (a * r g.toAdd)
      map_one' := by simp
      map_mul' := by
        intro g h
        change Circle.exp (a * r (g.toAdd + h.toAdd)) = _
        rw [map_add, mul_add, Circle.exp_add] }
  let ψ : Phase Γ := ⟨φ, continuous_of_discreteTopology⟩
  have hψ : wave (-u) ψ ≠ 1 := by
    change (Circle.exp (a * r (-u)) : ℂ) ≠ 1
    rw [show a * r (-u) = Real.pi from div_mul_cancel₀ _ hn]
    exact fun h ↦ Circle.exp_pi_ne_one (Subtype.ext (h.trans Circle.coe_one.symm))
  have he : wave (-u) ψ * (∫ χ, wave (-u) χ ∂μ) = ∫ χ, wave (-u) χ ∂μ := by
    rw [← integral_const_mul]
    calc
      _ = ∫ χ, wave (-u) (ψ * χ) ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun χ ↦ (Circle.coe_mul (ψ _) (χ _)).symm
      _ = _ := integral_mul_left_eq_self (fun χ ↦ wave (-u) χ) ψ
  by_contra hz
  exact hψ (mul_right_cancel₀ hz (he.trans (one_mul _).symm))

theorem scalar_project [DecidableEq Γ] (μ : Measure (Phase Γ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (r : Γ →+ ℝ) (hr : Function.Injective r) (π : Δ →+ Γ) (w : Δ → ℂ)
    (q : Δ → ℂ) (hq : (Function.support q).Finite) (u : Γ) :
    coefficient μ (expand π w (fun _ ↦ LinearMap.id) q) u = project π w q u := by
  let δ : Γ → ℂ →ₗ[ℂ] ℂ := fun t ↦ (if t = 0 then (1 : ℂ) else 0) • LinearMap.id
  have hd : ∀ t c, coefficient μ (fun _ ↦ c) t = δ t c := by
    intro t c
    rw [scalar_coefficient μ r hr]
    exact mul_comm _ _
  rw [coefficient_expand π w _ (fun c ↦ integrable_const c) δ hd q hq]
  unfold pair project
  congr 1
  funext a
  simp only [δ, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  ring

/-- Finite boundary proposition, in function form. With M the space of d × d matrices,
take J χ to send m to tr(m J(χ)). Thus the conclusion is tr(P J) = q almost everywhere
on each good fibre. The witnesses P and q are independent of the twisting character,
backward density and Haar realization. -/
theorem finite_laurent_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Γ] [Countable Γ] [Module.Finite ℂ M]
    (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    (K : (ι → ℤ) → M) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|) :
    ∃ (P : (ι → ℤ) → M) (q : (ι → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (μ : Measure (Phase Γ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
        (w : (ι → ℤ) → ℂ) (J : Phase Γ → M →ₗ[ℂ] ℂ) (j : Γ → M →ₗ[ℂ] ℂ),
        (∀ a b, w (a+b) = w a * w b) →
        (∀ m, Integrable (fun χ ↦ J χ m) μ) →
        (∀ t m, coefficient μ (fun χ ↦ J χ m) t = j t m) →
        (∀ t, j t ≠ 0 → |r t| ≤ H) →
        (∀ t, pair π w j K t = if t = 0 then 1 else 0) →
        expand π w J P =ᵐ[μ] expand π w (fun _ ↦ LinearMap.id) q := by
  obtain ⟨P, q, hp, hq, hn, hf⟩ := finite_boundary π r K H C hH hC hcone
  refine ⟨P, q, hp, hq, hn, ?_⟩
  intro μ _ _ w J j hw hJ hj hs hd
  apply unique (expand_integrable π w J hJ P hp)
    (expand_integrable π w (fun _ ↦ LinearMap.id) (fun c ↦ integrable_const c) q hq)
  intro u
  rw [coefficient_expand π w J hJ j hj P hp, scalar_project μ r hr π w q hq]
  exact hf w j hw hs hd u

end IET.Boundary

end
