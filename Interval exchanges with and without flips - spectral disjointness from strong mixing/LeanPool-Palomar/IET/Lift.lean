module
public import IET.CoverMeasure
public import IET.Koopman

/-! # The two sheets, the lifted map, and its inverse -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Classical Topology ENNReal

namespace IET.Cover
noncomputable section

variable {a b : ℝ} {μ : Measure ℝ} {T R : ℝ → ℝ} {P : Set ℝ}

def step (b : ℝ) (P : Set ℝ) (T : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ P then mirror b (T x) else T x

def lift (b : ℝ) (P : Set ℝ) (T : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z < b then step b P T z else mirror b (step b P T (mirror b z))

theorem meas_step (b : ℝ) (hp : MeasurableSet P) (ht : Measurable T) :
    Measurable (step b P T) := Measurable.ite hp ((meas_mirror b).comp ht) ht

theorem meas_lift (b : ℝ) (hp : MeasurableSet P) (ht : Measurable T) :
    Measurable (lift b P T) :=
  Measurable.ite measurableSet_Iio (meas_step b hp ht)
    ((meas_mirror b).comp ((meas_step b hp ht).comp (meas_mirror b)))

theorem first {x : ℝ} (hx : x < b) : lift b P T x = step b P T x := ite_eq_left hx

theorem second {x : ℝ} (hx : x < b) :
    lift b P T (mirror b x) = mirror b (step b P T x) := by
  simp [lift, (right hx).not_gt]

theorem two_sheets {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ᵐ x ∂μ, f x = g x ∧ f (mirror b x) = g (mirror b x)) :
    f =ᵐ[doubled b μ] g := by
  apply Measure.ae_smul_measure
  apply ae_add_measure_iff.mpr
  refine ⟨he.mono fun _ hx => hx.1, ?_⟩
  exact (ae_map_iff (meas_mirror b).aemeasurable (measurableSet_eq_fun hf hg)).mpr
    (he.mono fun _ hx => hx.2)

theorem branch_pair (b : ℝ) (hp : MeasurableSet P) (ht : Measurable T) :
    μ.map (step b P T) + μ.map (mirror b ∘ step b P T) =
      μ.map T + μ.map (mirror b ∘ T) := by
  have he : μ.restrict P + μ.restrict Pᶜ = μ := Measure.restrict_add_restrict_compl hp
  have h₁ : step b P T =ᵐ[μ.restrict P] mirror b ∘ T :=
    (ae_restrict_mem hp).mono fun _ hx => ite_eq_left hx
  have h₂ : step b P T =ᵐ[μ.restrict Pᶜ] T :=
    (ae_restrict_mem hp.compl).mono fun _ hx => ite_eq_right hx
  have h₃ : mirror b ∘ step b P T =ᵐ[μ.restrict P] T := by
    filter_upwards [h₁] with x hx
    simp [hx]
  have h₄ : mirror b ∘ step b P T =ᵐ[μ.restrict Pᶜ] mirror b ∘ T := h₂.fun_comp _
  rw [← he, Measure.map_add _ _ (meas_step b hp ht),
    Measure.map_add _ _ ((meas_mirror b).comp (meas_step b hp ht)),
    Measure.map_add _ _ ht, Measure.map_add _ _ ((meas_mirror b).comp ht),
    Measure.map_congr h₁, Measure.map_congr h₂, Measure.map_congr h₃, Measure.map_congr h₄]
  ac_rfl

theorem lift_pres (h : IntervalModel a b μ T) (hp : MeasurableSet P) :
    MeasurePreserving (lift b P T) (doubled b μ) (doubled b μ) := by
  have hm := meas_lift b hp h.preserves.measurable
  have h₁ : lift b P T =ᵐ[μ] step b P T := (mem h).mono fun _ hx => first hx.2
  have h₂ : lift b P T ∘ mirror b =ᵐ[μ] mirror b ∘ step b P T :=
    (mem h).mono fun _ hx => second hx.2
  refine ⟨hm, ?_⟩
  unfold doubled
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_map hm (meas_mirror b), Measure.map_congr h₁, Measure.map_congr h₂,
    branch_pair b hp h.preserves.measurable, ← Measure.map_map (meas_mirror b)
      h.preserves.measurable, h.preserves.map_eq]

theorem factor (h : IntervalModel a b μ T) (hp : MeasurableSet P) :
    fold b ∘ lift b P T =ᵐ[doubled b μ] T ∘ fold b := by
  apply two_sheets ((meas_fold b).comp (meas_lift b hp h.preserves.measurable))
    (h.preserves.measurable.comp (meas_fold b))
  filter_upwards [mem h, h.preserves.quasiMeasurePreserving.ae (mem h)] with x hx ht
  simp only [Function.comp_apply, first hx.2, second hx.2]
  by_cases hx' : x ∈ P <;>
    simp [fold, step, hx', hx.2, ht.2, (right hx.2).not_gt, (right ht.2).not_gt]

theorem model (h : IntervalModel a b μ T) (hp : MeasurableSet P) :
    IntervalModel a (mirror b a) (doubled b μ) (lift b P T) := by
  refine ⟨h.lt.trans (right h.lt), length h, ?_, lift_pres h hp, ?_⟩
  · have hm := (fold_pres h).map_eq
    let _ := h.prob
    constructor
    have hu := congrArg (fun ν : Measure ℝ => ν univ) hm
    simpa only [Measure.map_apply (meas_fold b) MeasurableSet.univ, preimage_univ,
      measure_univ] using hu
  · obtain ⟨R, hr, hi⟩ := h.inverse
    have hm := meas_lift b (hp.preimage hr) hr
    refine ⟨lift b (R ⁻¹' P) R, hm,
      two_sheets (hm.comp (meas_lift b hp h.preserves.measurable)) measurable_id ?_⟩
    filter_upwards [mem h, h.preserves.quasiMeasurePreserving.ae (mem h), hi] with x hx ht hx'
    change R (T x) = x at hx'
    simp only [Function.comp_apply, first hx.2, second hx.2, id_eq]
    by_cases hP : x ∈ P <;> simp only [step, hP, ite_true, ite_false, twice] <;>
      simp [first ht.2, second ht.2, step, hx', hP]

end
end IET.Cover
