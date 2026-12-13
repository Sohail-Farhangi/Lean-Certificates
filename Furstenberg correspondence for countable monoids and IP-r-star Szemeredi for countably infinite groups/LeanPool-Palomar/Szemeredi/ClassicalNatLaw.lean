module
public import Szemeredi.ClassicalNatBase

/-! # Finite interval laws and the boundary term for translation by one -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter TopologicalSpace ProbabilityTheory
open scoped Classical Topology ENNReal

namespace Szemeredi.ClassicalNat

def intervalLaw (N : ℕ) : ProbabilityMeasure ℕ := by
  refine ⟨uniformOn (Finset.Icc 1 (max 1 N) : Finset ℕ),isProbabilityMeasure_uniformOn
    (Finset.finite_toSet _) ?_⟩
  exact ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩

theorem intervalLaw_real (A : Set ℕ) (N : ℕ) (hN : 1 ≤ N) :
    (intervalLaw N : Measure ℕ).real A = frequency A N := by
  have he : (↑(Finset.Icc 1 N) : Set ℕ) ∩ A =
      ↑((Finset.Icc 1 N).filter (· ∈ A)) := by ext; simp
  rw [measureReal_def]
  change (uniformOn (Finset.Icc 1 (max 1 N) : Finset ℕ) A).toReal = _
  rw [max_eq_right hN, uniformOn,cond_apply (Finset.measurableSet _),he,
    Measure.count_apply_finset,Measure.count_apply_finset,Nat.card_Icc,Nat.add_sub_cancel,
    ← ENNReal.div_eq_inv_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rfl

theorem name_meas (B : Set ℕ) : Measurable (name B) := measurable_of_countable _

def empirical (B : Set ℕ) (N : ℕ) : ProbabilityMeasure Space :=
  (intervalLaw N).map (name B)

theorem empirical_real (B : Set ℕ) {A : Set Space} (ha : MeasurableSet A)
    {N : ℕ} (hN : 1 ≤ N) :
    (empirical B N : Measure Space).real A = frequency (name B ⁻¹' A) N := by
  have hp : MeasurePreserving (name B) (intervalLaw N : Measure ℕ)
      (empirical B N : Measure Space) := ⟨name_meas B,rfl⟩
  rw [← hp.measureReal_preimage ha.nullMeasurableSet,intervalLaw_real _ _ hN]

def countBit (B : Set ℕ) (A : Set Space) (n : ℕ) : ℝ :=
  if name B n ∈ A then 1 else 0

theorem countBit_bounds (B : Set ℕ) (A : Set Space) (n : ℕ) :
    0 ≤ countBit B A n ∧ countBit B A n ≤ 1 := by
  unfold countBit
  split <;> simp

theorem boundary_term (B : Set ℕ) (A : Set Space) {N : ℕ} (hN : 1 ≤ N) :
    frequency (name B ⁻¹' (shift ⁻¹' A)) N - frequency (name B ⁻¹' A) N =
      (countBit B A (N+1) - countBit B A 1) / N := by
  unfold frequency
  rw [← sub_div,← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_sub_distrib,
    ← Finset.sum_Icc_sub hN]
  refine congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun n _ => ?_)
  simp only [mem_preimage,name_succ,countBit]

theorem boundary_le (B : Set ℕ) (A : Set Space) {N : ℕ} (hN : 1 ≤ N) :
    ‖frequency (name B ⁻¹' (shift ⁻¹' A)) N - frequency (name B ⁻¹' A) N‖ ≤ 1 / (N : ℝ) := by
  rw [boundary_term B A hN, Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  obtain ⟨h₀,h₁⟩ := countBit_bounds B A (N+1)
  obtain ⟨h₂,h₃⟩ := countBit_bounds B A 1
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

def law (B : Set ℕ) (p : Ultrafilter ℕ) : ProbabilityMeasure Space :=
  Graph.limit p (empirical B)

variable {p : Ultrafilter ℕ} (B : Set ℕ) (hp : (p : Filter ℕ) ≤ atTop)
include hp

theorem frequency_limit {A : Set Space} (ha : IsClopen A) :
    Tendsto (frequency (name B ⁻¹' A)) (p : Filter ℕ) (𝓝 ((law B p : Measure Space).real A)) := by
  refine (Graph.clopen_tendsto (Graph.limit_tendsto p (empirical B)) ha).congr' ?_
  filter_upwards [hp (eventually_ge_atTop 1)] with N hN
  exact empirical_real B ha.isClosed.measurableSet hN

theorem translated_real {A : Set Space} (ha : IsClopen A) :
    (law B p : Measure Space).real (shift ⁻¹' A) = (law B p : Measure Space).real A := by
  have ht := (frequency_limit B hp (ha.preimage (move_continuous 1))).sub (frequency_limit B hp ha)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  simp only [sub_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_one_div_atTop_nhds_zero_nat.mono_left hp)
  filter_upwards [hp (eventually_ge_atTop 1)] with N hN
  exact boundary_le B A hN

end Szemeredi.ClassicalNat
