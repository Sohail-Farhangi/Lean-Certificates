module

public import IET.ClockSplit

/-!
# Every nontrivial lattice direction has an atomless marginal

Along a stable direction we see a nonzero integer multiple of the
spectral parameter. Along any other direction the nonzero moments
vanish identically. Both cases give Rajchman pushforwards on the
dual of the integers.
-/

@[expose] public section
noncomputable section

namespace IET.Clock

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy QuotientAddGroup
open scoped Topology

variable {G Δ : Type*} [AddCommGroup G] [AddCommGroup Δ]

theorem wave_zsmul (n : ℤ) (a : Δ) (χ : Phase Δ) :
    wave (n • a) χ = wave a χ ^ n := by
  let _ : TopologicalSpace (Multiplicative Δ) := ⊥
  change ((χ (Multiplicative.ofAdd (n • a)) : Circle) : ℂ) =
    ((χ (Multiplicative.ofAdd a) : Circle) : ℂ) ^ n
  rw [ofAdd_zsmul,map_zpow,Circle.coe_zpow]

theorem rajchman_no_atoms {σ : Measure Frequency} [IsFiniteMeasure σ]
    (hσ : Rajchman σ) : NullSingletonClass σ := by
  constructor
  intro χ
  by_contra h
  have ha : Measure.dirac χ ≪ σ := by
    intro E hE
    have hn : χ ∉ E := fun he => h (measure_mono_null (Set.singleton_subset_iff.mpr he) hE)
    simp [Measure.dirac_apply,hn]
  have hd := (hσ.of_ac ha).norm
  have he : Tendsto (fun _ : Time => (1 : ℝ)) cofinite (𝓝 0) := by
    simpa only [Function.comp_def,spectralFourier,integral_dirac,Circle.norm_coe,norm_zero] using hd
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)

def axis (ν : Measure (Phase Δ)) (a : Δ) : Measure Frequency :=
  ν.map (pull (zmultiplesHom Δ a))

instance axis_finite {ν : Measure (Phase Δ)} [IsFiniteMeasure ν] {a : Δ} :
    IsFiniteMeasure (axis ν a) := by unfold axis; infer_instance

theorem axis_moment (ν : Measure (Phase Δ)) (a : Δ) (g : Time) :
    spectralFourier (axis ν a) g = ∫ χ, wave (g.toAdd • a) χ ∂ν := by
  change (∫ χ, wave g.toAdd χ ∂ν.map (pull (zmultiplesHom Δ a))) = _
  rw [integral_map (pull_measurable _).aemeasurable (wave g.toAdd).continuous.aestronglyMeasurable]
  rfl

variable {σ : Measure Frequency} {h : ℕ → G →+ ℤ} {ν : Measure (Phase (Full h))}

theorem HasMoments.axis_decay (m : HasMoments σ h (fullMap h) ν) (d : Dichotomy h)
    (hσ : Rajchman σ) (a : Full h) (ha : a ≠ 0) : Rajchman (axis ν a) := by
  obtain ⟨x,hx⟩ := mk'_surjective (exactRel h) a
  change fullMap h x = a at hx
  subst a
  by_cases hs : x ∈ stable h
  · let b : stable h := ⟨x,hs⟩
    have hn : height h b ≠ 0 := fun he => ha
      ((eq_zero_iff x).mpr ((height_zero_iff h b).mp he))
    have hi : Function.Injective (fun g : Time => Multiplicative.ofAdd (g.toAdd • height h b)) := by
      intro g k he
      apply Multiplicative.toAdd.injective
      have hv := Multiplicative.ofAdd.injective he
      simp only [zsmul_eq_mul,Int.cast_id] at hv
      exact mul_right_cancel₀ hn hv
    apply (hσ.comp hi.tendsto_cofinite).congr'
    apply Eventually.of_forall
    intro g
    dsimp only [Function.comp_apply]
    rw [axis_moment, ← map_zsmul (fullMap h)]
    exact ((m.stable_moment (g.toAdd • b)).trans
      (congrArg (fun k => spectralFourier σ (.ofAdd k)) (map_zsmul (height h) _ b))).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cofinite_ne (1 : Time)] with g hg
    rw [axis_moment, ← map_zsmul (fullMap h)]
    exact (m.escaping_moment d hσ _ (fun he => hs (stable_saturated h g.toAdd
      (fun hz => hg (Multiplicative.toAdd.injective hz)) x he))).symm

variable [MeasurableSpace Circle] [BorelSpace Circle]

def coordinateLaw (μ : Measure (Phase Δ)) (a : Δ) : Measure Circle :=
  μ.map (dualEvaluation (Multiplicative.ofAdd a))

instance coordinate_probability (μ : Measure (Phase Δ)) [IsProbabilityMeasure μ] (a : Δ) :
    IsProbabilityMeasure (coordinateLaw μ a) := by unfold coordinateLaw; infer_instance

theorem coordinate_moment (μ : Measure (Phase Δ)) (a : Δ) (n : ℤ) :
    (∫ z, (z : ℂ) ^ n ∂coordinateLaw μ a) = ∫ χ, wave (n • a) χ ∂μ := by
  have hm : Measurable (fun z : Circle => (z : ℂ) ^ n) := by fun_prop
  rw [coordinateLaw, integral_map (dualEvaluation _).continuous.measurable.aemeasurable
    hm.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun χ => (wave_zsmul n a χ).symm)

theorem HasMoments.coordinate_atomless [IsFiniteMeasure ν]
    (m : HasMoments σ h (fullMap h) ν) (d : Dichotomy h) (hσ : Rajchman σ)
    (a : Full h) (ha : a ≠ 0) : NullSingletonClass (coordinateLaw ν a) := by
  let _ := rajchman_no_atoms (m.axis_decay d hσ a ha)
  let u := dualEvaluation (Multiplicative.ofAdd (1 : ℤ))
  have hi : Function.Injective u := by
    intro χ ψ he
    apply phase_ext
    intro v
    have he' : wave 1 χ = wave 1 ψ := congrArg (fun z : Circle => (z : ℂ)) he
    have hw : v • (1 : ℤ) = v := by simp
    rw [← hw,wave_zsmul,wave_zsmul,he']
  have he : coordinateLaw ν a = (axis ν a).map u := by
    rw [axis,Measure.map_map u.continuous.measurable (pull_measurable _)]
    unfold coordinateLaw
    congr 1
    funext χ
    change dualEvaluation (.ofAdd a) χ = dualEvaluation (.ofAdd ((1 : ℤ) • a)) χ
    rw [one_zsmul]
  rw [he]
  constructor
  intro z
  rw [Measure.map_apply u.continuous.measurable (measurableSet_singleton z)]
  exact (Set.subsingleton_singleton.preimage hi).measure_zero _

end IET.Clock

end
