module
public import Witness.ColumnJoint
/-! Uniform asymptotic independence, via approximation in symmetric difference. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
open scoped symmDiff Topology
variable {X : Type*} [MeasurableSpace X]

theorem set_distance (μ : Measure X) [IsFiniteMeasure μ] (A B : Set X) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have h₁ : A ⊆ B ∪ (A ∆ B) := fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨hx,hb⟩)

  have h₂ : B ⊆ A ∪ (A ∆ B) := fun x hx => by
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr (Or.inr ⟨hx,ha⟩)
  rw [abs_le]
  constructor <;> linarith [(measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _),
    (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)]

theorem set_inter_distance (μ : Measure X) [IsFiniteMeasure μ] (A B D : Set X) :
    |μ.real (D ∩ A) - μ.real (D ∩ B)| ≤ μ.real (A ∆ B) := by
  apply (set_distance μ _ _).trans
  refine measureReal_mono ?_
  rintro x (⟨⟨hd,ha⟩,hb⟩|⟨⟨hd,hb⟩,ha⟩)
  · exact Or.inl ⟨ha,fun h => hb ⟨hd,h⟩⟩
  · exact Or.inr ⟨hb,fun h => ha ⟨hd,h⟩⟩

theorem Exhausts.approx {D : Type*} {q : ℕ → X → D} (hq : Exhausts q)
    (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (ha : MeasurableSet A)
    {δ : ℝ} (hd : 0 < δ) : ∃ j B, μ.real (A ∆ (q j ⁻¹' B)) < δ := by
  obtain ⟨_,⟨j,B,rfl⟩,_,h⟩ := (hq.dense μ).fin_meas_approx ha (measure_ne_top _ _) _ hd
  exact ⟨j,B,(ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp h⟩

theorem Clock.asymptotic (C : Clock X) {A : Set (X × ZMod 2)} (ha : MeasurableSet A)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ I ⊆ Finset.range (C.radix j),
      |C.law.real (C.col j I ∩ A) - C.weight j I * C.law.real A| < δ := by
  obtain ⟨k,D,h⟩ := C.test_exhausts.approx C.law ha (half_pos hd)
  filter_upwards [eventually_ge_atTop k] with j hj
  intro I hi
  let E := C.test k ⁻¹' D
  let W := C.col j I
  have h1 := (set_inter_distance C.law A E W).trans_lt h
  unfold E W at h1
  rw [abs_lt,C.factor_lower hj hi] at h1
  have h2 := (set_distance C.law A E).trans_lt h
  have h3 : |C.weight j I * (C.law.real A - C.law.real E)| < δ/2 := by
    rw [abs_mul,abs_of_nonneg (C.weight_range hi).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (C.weight_range hi).2) h2
  rw [abs_lt] at h3 ⊢
  unfold E at h3
  constructor <;> linarith
end Witness
