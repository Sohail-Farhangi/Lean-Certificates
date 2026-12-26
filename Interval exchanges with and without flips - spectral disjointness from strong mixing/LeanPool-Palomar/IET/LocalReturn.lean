module

public import IET.LocalStrong
public import IET.LocalMap

/-!
# From first-return geometry to transport of local tests
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.OneLetter ContinuousLinearMap
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strong convergence of the adjoints on a moving test in the range
of the limiting isometry. -/
theorem adjoint_test {U : ℕ → H →ₗᵢ[ℂ] H} {x : ℕ → H} {s t : H}
    (hu : Tendsto (fun n => U n t) atTop (𝓝 s)) (hx : Tendsto x atTop (𝓝 s)) :
    Tendsto (fun n => adjoint (U n).toContinuousLinearMap (x n)) atTop (𝓝 t) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun n => ‖x n - U n t‖) atTop (𝓝 0) := by simpa using (hx.sub hu).norm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  let R := (U n).toContinuousLinearMap
  have he : adjoint R (U n t) = t := congrArg (fun A : H →L[ℂ] H => A t)
    (U n).adjoint_comp_self
  have hb : ‖adjoint R‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (U n).norm_toContinuousLinearMap_le
  have h := (adjoint R).le_of_opNorm_le hb (x n - U n t)
  rw [map_sub, he, one_mul] at h
  exact h

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ω : Measure Y} {T : X → X} {S : Y → Y}
  {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ}

/-- A normalized point and its first return are both good. On every
partial level, advancing the original clock by the return height is
the same as applying the normalized return to the base coordinate. -/
def Tower.Returns (t : Tower μ ω) (T : X → X) (S : Y → Y) (A : Set Y) (k : ℤ) : Prop :=
  ∃ m : ℕ, k = m ∧ ∀ᵐ y ∂ω, y ∈ A → y ∈ t.good ∧ S y ∈ t.good ∧
    ∀ l, T^[m] (t.view l y) = t.view l (S y)

/-- Exact transport on the good part, before any limit is taken.
The profile coefficients need not obey any covariance: the same
numbers multiply both sides. -/
theorem Tower.Returns.pair {t : Tower μ ω} {A : Set Y} {k : ℤ}
    (hr : t.Returns T S A k) (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ω ω)
    (hU : U.toLinearIsometry = pull hT) (hA : MeasurableSet A)
    (w : Fin t.q → ℂ) (s : Lp ℂ 2 ω) (F : Lp ℂ 2 μ) :
    ⟪cut ω hA s, t.average w (action U (.ofAdd k) F)⟫_ℂ =
      ⟪adjoint (pull hS).toContinuousLinearMap (cut ω hA s), t.average w F⟫_ℂ := by
  obtain ⟨m, rfl, h⟩ := hr
  rw [adjoint_inner_left, action_nat, hU, Tower.average_apply, Tower.average_apply,
    map_smul, map_sum, inner_smul_right, inner_smul_right, inner_sum, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [map_smul, inner_smul_right, inner_smul_right]
  congr 1
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  let p := t.piece l
  have hF : ((pull hT ^ m) F) =ᵐ[μ] F ∘ T^[m] := iterates_ae hT m F
  have he : cut ω hA s =ᵐ[ω] A.indicator s := cutFn_ae hA s
  have hp : (pull hS).toContinuousLinearMap (p.pull F) =ᵐ[ω]
      (t.good.indicator (F ∘ t.view l)) ∘ S :=
    (Lp.coeFn_compMeasurePreserving _ hS).trans
      (hS.quasiMeasurePreserving.ae_eq_comp (p.pull_ae F))
  filter_upwards [p.pull_ae ((pull hT ^ m) F), p.ae hF, hp, he, h]
    with y h₁ h₂ h₃ h₄ hy
  rw [h₄]
  by_cases hm : y ∈ A
  · obtain ⟨h₅, h₆, h₇⟩ := hy hm
    rw [h₁, indicator_of_mem h₅, Function.comp_apply, h₂ h₅, Function.comp_apply,
      h₇ l, h₃, Function.comp_apply, indicator_of_mem h₆]
    rfl
  · rw [indicator_of_notMem hm, inner_zero_left, inner_zero_left]

/-- Local test pairs: the source is supported on the branch and the
target pulls back under the limiting return to the source. -/
def Branch (hS : MeasurePreserving S ω ω) {B : ι → Set Y} (hB : ∀ i, MeasurableSet (B i))
    (i : ι) (s t : Lp ℂ 2 ω) : Prop :=
  cut ω (hB i) s = s ∧ pull hS t = s

variable [IsFiniteMeasure ω] [MetricSpace Y] [BorelSpace Y]
  [WeaklyLocallyCompactSpace Y] [ω.Regular]

/-- Sufficient geometric conditions at the non-limiting charts. -/
theorem returns_transport (hT : MeasurePreserving T μ μ)
    (hU : U.toLinearIsometry = pull hT) (hS : MeasurePreserving S ω ω)
    {R : ℕ → Y → Y} (hR : ∀ n, MeasurePreserving (R n) ω ω)
    (hlim : ∀ᵐ y ∂ω, Tendsto (fun n => R n y) atTop (𝓝 (S y)))
    {B : ι → Set Y} (hB : ∀ i, MeasurableSet (B i))
    {A : ℕ → ι → Set Y} (hA : ∀ n i, MeasurableSet (A n i))
    (hcut : ∀ i, ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ A n i ↔ y ∈ B i)
    {u : ℕ → Tower μ ω} {k : ℕ → ι → ℤ}
    (hr : ∀ i, ∀ᶠ n in atTop, (u n).Returns T (R n) (A n i) (k n i))
    (w : ∀ n, Fin (u n).q → ℂ) :
    ApproxTransport (Branch hS hB) (fun n => (u n).average (w n)) U k := by
  intro i s t h
  let x (n : ℕ) := cut ω (hA n i) s
  have hx : Tendsto x atTop (𝓝 s) := by
    have h₁ := strong_cut (fun n => hA n i) (hB i) (hcut i) s
    rw [h.1] at h₁
    exact h₁
  have ht := strong_pull hR hS hlim t
  rw [h.2] at ht
  refine ⟨x, fun n => adjoint (pull (hR n)).toContinuousLinearMap (x n),
    hx, adjoint_test (U := fun n => pull (hR n)) ht hx, ?_⟩
  filter_upwards [hr i] with n hn
  exact hn.pair hT (hR n) hU (hA n i) (w n) s

end IET.Local

end
