module

public import IET.OneLetterMeasure
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive observations without ergodicity

We only need the union of the forward orbit supports of the vector to
have full measure. An asymptotically invariant sequence of partial towers
of positive mass cannot avoid that union, even along a subsequence.
This also gives a uniform tolerance for approximating the vector by a
bounded continuous profile on each level.
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set IET.OneLetter
open scoped InnerProductSpace Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → X} {E : ℕ → Set X} {f : Lp ℂ 2 μ}

/-- The non-ergodic substitute for the usual hypothesis of ergodicity
and a nonzero vector. -/
def FullSupport (T : X → X) (f : Lp ℂ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ∃ i : ℕ, f (T^[i] x) ≠ 0

theorem fullSupport_of_ergodic (hT : Ergodic T μ) (hf : f ≠ 0) : FullSupport T f := by
  let S (i : ℕ) := Function.support (f ∘ T^[i])
  have hS (i : ℕ) : MeasurableSet (S i) :=
    measurableSet_support ((Lp.stronglyMeasurable f).measurable.comp (hT.measurable.iterate i))
  have hinv : T ⁻¹' (⋃ i, S i) ≤ᵐ[μ] ⋃ i, S i := by
    apply Eventually.of_forall
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show T x ∈ ⋃ i, S i from hx)
    exact mem_iUnion.mpr ⟨i+1, hi⟩
  rcases hT.ae_empty_or_univ_of_preimage_ae_le
      (MeasurableSet.iUnion hS).nullMeasurableSet hinv with hempty | hall
  · exfalso
    apply hf
    apply Lp.ext
    filter_upwards [hempty, Lp.coeFn_zero ℂ 2 μ] with x hx hz
    rw [hz, Pi.zero_apply]
    by_contra hne
    have hx' : x ∈ ⋃ i, S i := mem_iUnion.mpr ⟨0, hne⟩
    exact (show x ∉ (∅ : Set X) from notMem_empty _) (hx ▸ hx')
  · filter_upwards [hall] with x hx
    exact mem_iUnion.mp (show x ∈ ⋃ i, S i from hx.symm ▸ mem_univ x)

/-- If the restriction of the vector to the towers vanishes, the towers
must vanish. Only the escaping side of the symmetric difference is used. -/
theorem vanishing_towers (hT : MeasurePreserving T μ μ) (hf : FullSupport T f)
    (hE : ∀ n, MeasurableSet (E n))
    (hi : Tendsto (fun n => μ.real (E n \ T ⁻¹' E n)) atTop (𝓝 0))
    (hz : Tendsto (fun n => ‖cut μ (hE n) f‖) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) := by
  let S (i : ℕ) := Function.support (f ∘ T^[i])
  have hS (i : ℕ) : MeasurableSet (S i) :=
    measurableSet_support ((Lp.stronglyMeasurable f).measurable.comp (hT.measurable.iterate i))
  have hzero (i : ℕ) : Tendsto (fun n => μ.real (E n ∩ S i)) atTop (𝓝 0) := by
    induction i with
    | zero => exact vanishing_support hE hz (Lp.stronglyMeasurable f).measurable (ae_eq_refl _)
    | succ i ih =>
      have hlim := ih.add hi
      rw [zero_add] at hlim
      refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim
      have hs : E n ∩ S (i+1) ⊆ (T ⁻¹' (E n ∩ S i)) ∪ (E n \ T ⁻¹' E n) := by
        intro x hx
        by_cases h : T x ∈ E n
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr ⟨hx.1, h⟩
      refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
      rw [hT.measureReal_preimage ((hE n).inter (hS i)).nullMeasurableSet]
  refine (vanishing_iUnion S hS hzero).congr' (Eventually.of_forall fun n => ?_)
  exact congrArg ENNReal.toReal (measure_congr (show E n ∩ (⋃ i, S i) =ᵐ[μ] E n by
    filter_upwards [hf] with x hx
    have hs : x ∈ ⋃ i, S i := mem_iUnion.mpr hx
    simp [hs]))

/-- Positive partial towers see a uniform amount of the original vector. -/
theorem observation_lower (hT : MeasurePreserving T μ μ) (hf : FullSupport T f)
    (hE : ∀ n, MeasurableSet (E n))
    (hi : Tendsto (fun n => μ.real (E n \ T ⁻¹' E n)) atTop (𝓝 0))
    {m : ℝ} (hm : 0 < m) (he : ∀ᶠ n in atTop, m ≤ μ.real (E n)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, d ≤ ‖cut μ (hE n) f‖ := by
  by_contra! h
  have hs (k : ℕ) : ∃ n ≥ k, ‖cut μ (hE n) f‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨n, hn, hk⟩ := ((h _ (by positivity : 0 < 1 / ((k : ℝ) + 1))).and_eventually
      (eventually_ge_atTop k)).exists
    exact ⟨n, hk, hn⟩
  choose r hr hlt using hs
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  have hz : Tendsto (fun k => ‖cut μ (hE (r k)) f‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (hlt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact hm.not_ge <| ge_of_tendsto
    (vanishing_towers hT hf (E := E ∘ r) (fun k => hE (r k)) (hi.comp ht) hz) (ht.eventually he)

omit [IsFiniteMeasure μ] in
theorem cut_inner_self {A : Set X} (hA : MeasurableSet A) (f : Lp ℂ 2 μ) :
    ⟪cut μ hA f, f⟫_ℂ = ⟪cut μ hA f, cut μ hA f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  have ht : cut μ hA f =ᵐ[μ] A.indicator f := cutFn_ae hA f
  filter_upwards [ht] with x hx
  by_cases hm : x ∈ A <;> simp [hx, hm]

omit [IsFiniteMeasure μ] in
/-- A single tolerance for all profiles on all sufficiently late towers. -/
theorem stable_observation (hE : ∀ n, MeasurableSet (E n))
    {d : ℝ} (hd : 0 < d) (he : ∀ᶠ n in atTop, d ≤ ‖cut μ (hE n) f‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ w : Lp ℂ 2 μ,
      ‖w - cut μ (hE n) f‖ ≤ ε → d ^ 2 / 2 ≤ ‖⟪w, f⟫_ℂ‖ := by
  refine ⟨d ^ 2 / 2 / (‖f‖ + 1), by positivity, ?_⟩
  filter_upwards [he] with n hn
  intro w hw
  have h₁ : d ^ 2 ≤ ‖⟪cut μ (hE n) f, f⟫_ℂ‖ := by
    rw [cut_inner_self]
    simpa [inner_self_eq_norm_sq_to_K] using pow_le_pow_left₀ hd.le hn 2
  have h₂ : ‖⟪w, f⟫_ℂ - ⟪cut μ (hE n) f, f⟫_ℂ‖ ≤ d ^ 2 / 2 := by
    rw [← inner_sub_left]
    exact (norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left (lt_add_one _).le (norm_nonneg _)).trans <|
        (le_div_iff₀ (by positivity : 0 < ‖f‖ + 1)).mp hw
  linarith [abs_le.mp (abs_norm_sub_norm_le ⟪w,f⟫_ℂ ⟪cut μ (hE n) f,f⟫_ℂ)]

end IET.Local

end
