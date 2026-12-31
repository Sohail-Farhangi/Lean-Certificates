module

public import PMix.Statement
public import PMix.Consequences
public import Mathlib.MeasureTheory.Group.Measure

/-! # Factors and changes of origin

An a.e. intertwining identity for one iterate suffices. The exceptional
null set can change with n: the two correlations are equal for each n.
In particular the rigidity witness remains a single sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
namespace PMix

section Factor

variable {T S φ : ℝ → ℝ} {α : ℝ}
variable (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
  (hφ : MeasurePreserving φ μ μ)
  (h : (fun x ↦ φ (T x)) =ᵐ[μ] (fun x ↦ S (φ x)))

include hT h in
theorem intertwine_iterate (n : ℕ) :
    (fun x ↦ φ (T^[n] x)) =ᵐ[μ] (fun x ↦ S^[n] (φ x)) := by
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    filter_upwards [ih, (hT.iterate n).quasiMeasurePreserving.ae_eq_comp h] with x hx he
    change φ (T (T^[n] x)) = S (φ (T^[n] x)) at he
    rw [Function.iterate_succ_apply', he, hx, Function.iterate_succ_apply']

include hT hS hφ h

theorem corr_factor {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    corr T (φ ⁻¹' A) (φ ⁻¹' B) = corr S A B := by
  funext n
  unfold corr
  rw [← hφ.measureReal_preimage (hA.inter (hB.preimage (hS.iterate n).measurable)).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [intertwine_iterate hT h n] with x hx
  exact propext (show (φ x ∈ A ∧ φ (T^[n] x) ∈ B) ↔
      (φ x ∈ A ∧ S^[n] (φ x) ∈ B) by rw [hx])

theorem PM.factor (hp : PM T α) : PM S α := by
  intro A B hA hB
  have hi := hp _ _ (hA.preimage hφ.measurable) (hB.preimage hφ.measurable)
  rwa [hφ.measureReal_preimage hA.nullMeasurableSet, hφ.measureReal_preimage hB.nullMeasurableSet,
    corr_factor hT hS hφ h hA hB] at hi

theorem PR.factor (hp : PR T α) : PR S α := by
  obtain ⟨q, hq, hq'⟩ := hp
  refine ⟨q, hq, ?_⟩
  intro A hA
  have hi := hq' _ (hA.preimage hφ.measurable)
  rwa [hφ.measureReal_preimage hA.nullMeasurableSet, corr_factor hT hS hφ h hA hA] at hi

theorem simultaneous.factor (hp : simultaneous T) : simultaneous S := by
  obtain ⟨a, ha, ha', hpm, hpr⟩ := hp
  exact ⟨a, ha, ha', hpm.factor hT hS hφ h, hpr.factor hT hS hφ h⟩

theorem hasPM.factor (hp : hasPM T) : hasPM S := by
  obtain ⟨a, ha, ha', hpm⟩ := hp
  exact ⟨a, ha, ha', hpm.factor hT hS hφ h⟩

end Factor

/-- The representative of t−b modulo 1 on the original half-open interval. -/
def shiftOrigin (b t : ℝ) : ℝ := if t < b then t + 1 - b else t - b

theorem shiftOrigin_measurable (b : ℝ) : Measurable (shiftOrigin b) :=
  Measurable.ite (show MeasurableSet {x | x < b} from measurableSet_Iio)
    ((measurable_id.add_const 1).sub_const b) (measurable_id.sub_const b)

private theorem shifted_slice {a b x y : ℝ} {f : ℝ → ℝ} (d : ℝ)
    (hx : x = a + d) (hy : y = b + d) (hf : ∀ t ∈ Ico a b, f t = t + d) :
    (volume.restrict (Ico a b)).map f = volume.restrict (Ico x y) := by
  have ht : MeasurePreserving (fun t ↦ t + d) volume volume :=
    ⟨measurable_id.add_const d, map_add_right_eq_self _ _⟩
  have hs : (fun t ↦ t + d) ⁻¹' Ico x y = Ico a b := by
    ext t
    simp [hx, hy]
  have he : f =ᵐ[volume.restrict (Ico a b)] (fun t ↦ t + d) :=
    (ae_restrict_mem measurableSet_Ico).mono hf
  rw [Measure.map_congr he, ← hs]
  exact (ht.restrict_preimage measurableSet_Ico).map_eq

private theorem mu_split {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    μ = volume.restrict (Ico 0 b) + volume.restrict (Ico b 1) := by
  unfold μ
  rw [← Ico_union_Ico_eq_Ico hb hb', Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico]

theorem shiftOrigin_preserves {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    MeasurePreserving (shiftOrigin b) μ μ := by
  refine ⟨shiftOrigin_measurable _, ?_⟩
  have h0 : (volume.restrict (Ico 0 b)).map (shiftOrigin b) =
      volume.restrict (Ico (1-b) 1) := by
    refine shifted_slice (1-b) (by ring) (by ring) ?_
    intro x hx
    rw [shiftOrigin, ite_eq_left hx.2]
    ring
  have h1 : (volume.restrict (Ico b 1)).map (shiftOrigin b) =
      volume.restrict (Ico 0 (1-b)) := by
    refine shifted_slice (-b) (by ring) (by ring) ?_
    intro x hx
    rw [shiftOrigin, ite_eq_right (not_lt.mpr hx.1), sub_eq_add_neg]
  conv_lhs => rw [mu_split hb.le hb'.le]
  rw [Measure.map_add _ _ (shiftOrigin_measurable _), h0, h1, add_comm]
  exact (mu_split (sub_nonneg.mpr hb'.le) (sub_le_self _ hb.le)).symm

end PMix
