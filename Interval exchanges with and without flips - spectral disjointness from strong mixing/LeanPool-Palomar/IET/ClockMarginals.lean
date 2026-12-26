module

public import IET.ClockProduct

/-!
# Classification of the coordinate laws

In the dual-of-integers convention, all but at most one coordinate
have Haar law. The exceptional coordinate, if present, is an integral
multiple of the initial spectral parameter.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup

variable {G : Type*} [AddCommGroup G] {h : ℕ → G →+ ℤ}
  {σ : Measure Frequency} {ν : Measure (Phase (Full h))} [IsProbabilityMeasure ν]

theorem HasMoments.diffuse_haar (m : HasMoments σ h (fullMap h) ν) (d : Dichotomy h)
    (hσ : Rajchman σ) (a : Full h) (ha : drop h a ≠ 0) :
    axis ν a = uniform ℤ := by
  apply moment_ext
  intro n
  by_cases hn : n = 0
  · unfold axis
    simp [hn,wave_zero]
  obtain ⟨x,rfl⟩ := mk'_surjective (exactRel h) a
  have he : n • x ∉ stable h := fun hs =>
    ha ((eq_zero_iff x).mpr (stable_saturated h n hn x hs))
  rw [haar_moment (uniform ℤ) _ hn]
  change spectralFourier (axis ν (fullMap h x)) (.ofAdd n) = _
  rw [axis_moment,← map_zsmul (fullMap h)]
  exact m.escaping_moment d hσ _ he

theorem HasMoments.stable_multiple [IsProbabilityMeasure σ]
    (m : HasMoments σ h (fullMap h) ν)
    (a : Full h) (ha : drop h a = 0) (hne : a ≠ 0) :
    ∃ b : ℤ, b ≠ 0 ∧ axis ν a = σ.map (pull (zmultiplesHom ℤ b)) := by
  obtain ⟨x,rfl⟩ := mk'_surjective (exactRel h) a
  let y : stable h := ⟨x,(eq_zero_iff x).mp ha⟩
  refine ⟨height h y, fun he => hne ((eq_zero_iff x).mpr ((height_zero_iff h y).mp he)),?_⟩
  apply moment_ext
  intro n
  change spectralFourier (axis ν (fullMap h x)) (.ofAdd n) =
    spectralFourier (axis σ (height h y)) (.ofAdd n)
  rw [axis_moment,axis_moment,← map_zsmul (fullMap h),← map_zsmul (height h)]
  exact m.stable_moment (n • y)

theorem HasMoments.at_most_one {k : ℕ} {e : Full h ≃+ (Fin k → ℤ)}
    (m : HasMoments σ h (fullMap h) ν) (d : Dichotomy h)
    (hσ : Rajchman σ) (he : Adapted e (drop h)) :
    {i | axis ν (generator e i) ≠ uniform ℤ}.Subsingleton := by
  intro i hi j hj
  have hi' : drop h (generator e i) = 0 := by
    by_contra hn
    exact hi (m.diffuse_haar d hσ _ hn)
  have hj' : drop h (generator e j) = 0 := by
    by_contra hn
    exact hj (m.diffuse_haar d hσ _ hn)
  exact he _ _ hi' hj' i j (by simp [generator]) (by simp [generator])

variable [MeasurableSpace Circle] [BorelSpace Circle]

omit [IsProbabilityMeasure ν] in
theorem factors_eq_axis {k : ℕ} (e : Full h ≃+ (Fin k → ℤ)) (i : Fin k) :
    factors e ν i = (axis ν (generator e i)).map
      (dualEvaluation (Multiplicative.ofAdd (1 : ℤ))) := by
  rw [axis,Measure.map_map (dualEvaluation _).continuous.measurable (pull_measurable _)]
  unfold factors coordinateLaw
  congr 1
  funext χ
  change dualEvaluation (.ofAdd (generator e i)) χ =
    dualEvaluation (.ofAdd ((1 : ℤ) • generator e i)) χ
  rw [one_zsmul]

end IET.Clock

end
