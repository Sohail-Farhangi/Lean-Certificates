module

public import IET.LocalReturn
public import IET.LocalAdjoint

/-!
# The local-map proposition

The input below consists of geometry of the original partial towers and
normalized returns, the support condition on the original vector, and
limiting spectral moments. It does not posit any limiting operators or
nonzero limiting correlations.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.OneLetter IET.Boundary IET.Clock Mixing
open scoped InnerProductSpace Topology

variable {H E G Δ ι : Type*} [AddCommGroup G] [AddCommGroup Δ]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem fixed_test {A : ℕ → E →L[ℂ] H} {s : ℕ → H} {v : H} {f : E} {C d : ℝ}
    (hs : Tendsto s atTop (𝓝 v)) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ C)
    (hd : 0 < d) (h : ∀ᶠ n in atTop, d ≤ ‖⟪s n, A n f⟫_ℂ‖) :
    ∀ᶠ n in atTop, d/2 ≤ ‖⟪v, A n f⟫_ℂ‖ := by
  have ht : Tendsto (fun n => ‖s n - v‖ * (C * ‖f‖)) atTop (𝓝 0) := by
    simpa using (hs.sub_const v).norm.mul_const (C * ‖f‖)
  filter_upwards [h, hA, ht.eventually (gt_mem_nhds (half_pos hd))] with n hn ha he
  have he' : ‖⟪s n, A n f⟫_ℂ - ⟪v, A n f⟫_ℂ‖ < d/2 := by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans_lt <| (mul_le_mul_of_nonneg_left
      ((A n).le_of_opNorm_le ha _) (norm_nonneg _)).trans_lt he
  linarith [abs_le.mp (abs_norm_sub_norm_le ⟪s n,A n f⟫_ℂ ⟪v,A n f⟫_ℂ)]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ω : Measure Y} {T : X → X} {S : Y → Y}
  {ν : Measure (Phase Δ)}
  {B : ι → Set Y}

theorem cut_fix {A : Set Y} (hA : MeasurableSet A) {s : Lp ℂ 2 ω}
    (h : ∀ᵐ y ∂ω, y ∉ A → s y = 0) : cut ω hA s = s := by
  apply Lp.ext
  have he : cut ω hA s =ᵐ[ω] A.indicator s := cutFn_ae hA s
  filter_upwards [he, h] with y hy hy'
  by_cases hm : y ∈ A
  · rw [hy, indicator_of_mem hm]
  · rw [hy, indicator_of_notMem hm, hy' hm]

theorem cut_pair {A : Set Y} (hA : MeasurableSet A) (s t : Lp ℂ 2 ω) :
    ⟪s, cut ω hA t⟫_ℂ = ⟪cut ω hA s, t⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have hs : cut ω hA s =ᵐ[ω] A.indicator s := cutFn_ae hA s
  have ht : cut ω hA t =ᵐ[ω] A.indicator t := cutFn_ae hA t
  filter_upwards [hs, ht] with y h₁ h₂
  by_cases h : y ∈ A <;> simp [h₁, h₂, h]

/-- The transport law on all test pairs is the pointwise identity on
each letter, provided the limiting return is invertible modulo zero. -/
theorem Transport.on_branch {hS : MeasurePreserving S ω ω} {hB : ∀ i, MeasurableSet (B i)}
    {g : ι → Δ} {L : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ω} (h : Transport (Branch hS hB) g L)
    (hs : Function.Surjective (pull hS)) (i : ι) (p : Lp ℂ 2 ν) :
    ∀ᵐ y ∂ω, y ∈ B i → L (phaseShift ν (g i) p) y = L p (S y) := by
  have he : cut ω (hB i) (L (phaseShift ν (g i) p)) = cut ω (hB i) (pull hS (L p)) := by
    apply ext_inner_left ℂ
    intro q
    obtain ⟨r, hr⟩ := hs (cut ω (hB i) q)
    have ht : cut ω (hB i) (cut ω (hB i) q) = cut ω (hB i) q := by
      apply cut_fix
      have hq : cut ω (hB i) q =ᵐ[ω] (B i).indicator q := cutFn_ae (hB i) q
      filter_upwards [hq] with y hy hn
      rw [hy, indicator_of_notMem hn]
    rw [cut_pair, cut_pair, h i _ r ⟨ht, hr⟩ p, ← hr, LinearIsometry.inner_map_map]
  have h₁ : cut ω (hB i) (L (phaseShift ν (g i) p)) =ᵐ[ω]
      (B i).indicator (L (phaseShift ν (g i) p)) := cutFn_ae (hB i) _
  have h₂ : cut ω (hB i) (pull hS (L p)) =ᵐ[ω] (B i).indicator (pull hS (L p)) :=
    cutFn_ae (hB i) _
  rw [he] at h₁
  filter_upwards [h₁.symm.trans h₂, Lp.coeFn_compMeasurePreserving (L p) hS] with y hy hz hm
  rw [indicator_of_mem hm, indicator_of_mem hm] at hy
  exact hy.trans hz

variable [IsFiniteMeasure μ] [IsFiniteMeasure ω] [IsFiniteMeasure ν]
  [MetricSpace X] [BorelSpace X] [WeaklyLocallyCompactSpace X] [μ.Regular]
  [MetricSpace Y] [BorelSpace Y] [WeaklyLocallyCompactSpace Y] [ω.Regular]
  {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ} {f : Lp ℂ 2 μ}
  {R : ℕ → Y → Y} {A : ℕ → ι → Set Y} {u : ℕ → Tower μ ω}

/-- The normalized return data which are needed for all local-map tests.
The good sets may omit endpoints or more general sets of vanishing mass. -/
structure Charts (T : X → X) (S : Y → Y) (ω : Measure Y)
    (B : ι → Set Y) (u : ℕ → Tower μ ω) (k : ℕ → ι → ℤ) where
  R : ℕ → Y → Y
  A : ℕ → ι → Set Y
  meas : ∀ n i, MeasurableSet (A n i)
  pres : ∀ n, MeasurePreserving (R n) ω ω
  lim : ∀ᵐ y ∂ω, Tendsto (fun n => R n y) atTop (𝓝 (S y))
  cuts : ∀ i, ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ A n i ↔ y ∈ B i
  returns : ∀ i, ∀ᶠ n in atTop, (u n).Returns T (R n) (A n i) (k n i)

/-- Quantitative geometry of a single reference letter. -/
structure Witness (T : X → X) (u : ℕ → Tower μ ω) (D : Set Y) where
  ref : ∀ n, Reference (u n)
  z : ∀ n, Fin (u n).q → X
  c : ℝ
  pos : 0 < c
  mass : 0 < ω.real D
  cuts : ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ (ref n).base ↔ y ∈ D
  advance : ∀ n, (u n).Advances T
  height : ∀ n, 0 < (u n).q
  shrink : Tendsto (fun n => (u n).a) atTop (𝓝 0)
  size : Tendsto (fun n => (u n).a * (u n).q) atTop (𝓝 c)
  close : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∀ l, ∀ x ∈ (ref n).part l, dist (z n l) x < δ

/-- Local-map proposition, allowing nonergodic original maps. -/
theorem tower_local_map [Countable Δ] (hT : MeasurePreserving T μ μ)
    (hU : U.toLinearIsometry = pull hT) (hf : FullSupport T f)
    (hS : MeasurePreserving S ω ω) (hB : ∀ i, MeasurableSet (B i))
    (h : ℕ → G →+ ℤ) (π : G →+ Δ) (hp : Function.Surjective π)
    (hM : HasMoments (dualVectorSpectralMeasure (action U) f) h π ν)
    (g : ι → G) (chart : Charts T S ω B u (fun n i => h n (g i)))
    (i₀ : ι) (v : Witness T u (B i₀)) :
    ∃ L : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ω, ⟪flag ω (hB i₀), L (phaseVec ν 0)⟫_ℂ ≠ 0 ∧
      Transport (Branch hS hB) (π ∘ g) L := by
  have hm := mass_limit (fun n => (v.ref n).meas) (hB i₀) v.cuts
  obtain ⟨d, hd, hlow⟩ := Reference.lower v.ref hT v.advance v.height v.shrink
    v.pos v.mass v.size hm hf
  obtain ⟨ε, hε, htol⟩ := stable_observation (fun n => (v.ref n).measurable) hd hlow
  obtain ⟨V, M, _, hV, hclose⟩ := Reference.approximate v.ref v.z v.close f hε
  let w (n : ℕ) := V ∘ v.z n
  let F (n : ℕ) := (u n).average (w n)
  have htr : ApproxTransport (Branch hS hB) F U (fun n i => h n (g i)) :=
    returns_transport hT hU hS chart.pres chart.lim hB chart.meas chart.cuts chart.returns w
  have hbound : ∀ᶠ n in atTop, ‖F n‖ ≤ Real.sqrt ((v.c + 1) * M ^ 2) := by
    filter_upwards [v.size.eventually (gt_mem_nhds (lt_add_one _))] with n hn
    exact (u n).average_bound (w n) hn.le (fun l => hV _)
  have hpos : ∀ᶠ n in atTop, d ^ 2 / 2 ≤ ‖⟪flag ω (v.ref n).meas, F n f⟫_ℂ‖ := by
    filter_upwards [htol, hclose] with n hn hc
    unfold F
    rw [(v.ref n).pair]
    exact hn _ hc
  have ht := fixed_test (strong_flag (fun n => (v.ref n).meas) (hB i₀) v.cuts)
    hbound (by positivity : 0 < d ^ 2 / 2) hpos
  obtain ⟨L, _, hL, ht'⟩ := local_map U f F h π hp hM g (Branch hS hB) htr
    (Real.sqrt_nonneg _) hbound (by positivity : 0 < d ^ 2 / 2 / 2) ht
  exact ⟨L, hL, ht'⟩

end IET.Local

end
