module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The orientation cover on a doubled real interval -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace IET
open scoped Classical

/-- The mass is proportional to length. We carry the normalization separately
so that changing the endpoints does not create a dependent-type equality. -/
structure IntervalModel (a b : ℝ) (μ : Measure ℝ) (T : ℝ → ℝ) : Prop where
  lt : a < b
  length : ∃ c : ℝ≥0∞, μ = c • volume.restrict (Ioo a b)
  prob : IsProbabilityMeasure μ
  preserves : MeasurePreserving T μ μ
  inverse : ∃ R : ℝ → ℝ, Measurable R ∧ R ∘ T =ᵐ[μ] id

/-- Away from finitely many cut points, the map is locally a translation. -/
def Ordinary (a b : ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ F : Set ℝ, F.Finite ∧ ∀ x ∈ Ioo a b, x ∉ F →
    ∃ d : ℝ, ∀ᶠ y in 𝓝 x, T y = y + d

/-- The branch orientation is recorded by the measurable set of flipped points. -/
def Signed (a b : ℝ) (T : ℝ → ℝ) : Prop :=
  ∃ P : Set ℝ, MeasurableSet P ∧ ∃ F : Set ℝ, F.Finite ∧
    ∀ x ∈ Ioo a b, x ∉ F → ∃ d : ℝ, ∀ᶠ y in 𝓝 x,
      (y ∈ P ↔ x ∈ P) ∧ T y = (if x ∈ P then -y else y) + d

namespace Cover
noncomputable section
open scoped Classical

variable {a b : ℝ} {μ : Measure ℝ} {T : ℝ → ℝ}

def mirror (b x : ℝ) := 2*b - x
def doubled (b : ℝ) (μ : Measure ℝ) := (2 : ℝ≥0∞)⁻¹ • (μ + μ.map (mirror b))
def fold (b z : ℝ) := if z < b then z else mirror b z

theorem meas_mirror (b : ℝ) : Measurable (mirror b) :=
  measurable_const.sub measurable_id

theorem meas_fold (b : ℝ) : Measurable (fold b) :=
  Measurable.ite measurableSet_Iio measurable_id (meas_mirror b)

@[simp] theorem twice (x : ℝ) : mirror b (mirror b x) = x := by
  unfold mirror
  ring

theorem right {x : ℝ} (h : x < b) : b < mirror b x := by
  unfold mirror
  linarith

theorem mem (h : IntervalModel a b μ T) : ∀ᵐ x ∂μ, x ∈ Ioo a b := by
  obtain ⟨c, rfl⟩ := h.length
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) c

theorem length (h : IntervalModel a b μ T) :
    ∃ c : ℝ≥0∞, doubled b μ = c • volume.restrict (Ioo a (mirror b a)) := by
  obtain ⟨c, rfl⟩ := h.length
  have hm : MeasurePreserving (mirror b) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo b (mirror b a))) := by
    have hr : MeasurePreserving (mirror b) volume volume := volume.measurePreserving_sub_left (2*b)
    have he : mirror b ⁻¹' Ioo b (mirror b a) = Ioo a b := by
      ext x
      simp only [mem_preimage, mem_Ioo, mirror]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simpa only [he] using hr.restrict_preimage (measurableSet_Ioo (a := b) (b := mirror b a))
  refine ⟨(2 : ℝ≥0∞)⁻¹ * c, ?_⟩
  unfold doubled
  rw [(hm.smul_measure c).map_eq, ← smul_add, smul_smul]
  simp only [restrict_Ioo_eq_restrict_Ioc]
  rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc h.lt.le (right h.lt).le]

theorem fold_pres (h : IntervalModel a b μ T) :
    MeasurePreserving (fold b) (doubled b μ) μ := by
  have hl : fold b =ᵐ[μ] id := (mem h).mono fun x hx => ite_eq_left hx.2
  have hr : fold b ∘ mirror b =ᵐ[μ] id := by
    filter_upwards [mem h] with x hx
    simp [fold, (right hx.2).not_gt]
  refine ⟨meas_fold b, ?_⟩
  unfold doubled
  rw [Measure.map_smul _ (meas_fold b).aemeasurable, Measure.map_add _ _ (meas_fold b),
    Measure.map_map (meas_fold b) (meas_mirror b), Measure.map_congr hl,
    Measure.map_congr hr, Measure.map_id, ← two_smul ℝ≥0∞ μ, smul_smul,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

end
end Cover
end IET
