module
public import Katznelson.RouteCounts

/-! Reading the profile uses no uniqueness assumption and no conditional independence of the digits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {P : ℕ → Print V} {S : Set Profile}
  {D : Archive} {L : ℕ → ℕ}

theorem Counts.jumps (H : Counts P S) (i : ℕ) :
    Frequency (move V) (display P) {x | answer i x ≠ answer (i+1) x} (H.r i) := by
  obtain ⟨m,hm,h⟩ := H.sparse i
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with n hn
  intro a
  apply le_trans _ (hn a)
  apply Finset.sum_le_sum
  intro j _
  rw [← (move V).add]
  dsimp only
  by_cases hbad : ((P n).pic.view ((j:ℤ)+a)).bad i = true
  · rw [ite_eq_left hbad]
    unfold indicator
    split <;> norm_num
  rw [ite_eq_right hbad,indicator_of_notMem]
  simp only [mem_ofPred_eq,selected,not_ne_iff]
  exact choice_next (Bool.eq_false_iff.mpr hbad)

theorem Counts.read_limit [MeasurableSpace (Stream V)] [BorelSpace (Stream V)]
    (H : Counts P S) (W : Scans P D L) (C : Model (display P))
    {μ : ProbabilityMeasure C.space} (hi : C.act.InvariantLaw μ)
    {p : Profile} (ha : assigned C p μ) :
    Tendsto (fun i => (graphLaw C.act μ (L i) : Measure (C.space × C.space))
      (C.eye.test (p (D.question i)))) atTop (𝓝 1) := by
  have : MetrizableSpace (Stream V) := metric_stream
  apply (W.schedule.reader C).read_limit
  · intro i z
    apply Core.visits hi ((isOpen_discrete {z}).preimage (digit_cont i))
    apply uniform (H.large i) (H.rad i)
    filter_upwards [H.low i] with n hn
    intro a
    rw [digit_print,hn]
  have hv (i : ℕ) :
      (μ : Measure C.space) {x | answer i x.val ≠ answer (i+1) x.val} ≤ H.r i :=
    Core.visits hi (isOpen_ne_fun (answer_cont i) (answer_cont (i+1))) (H.jumps i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add H.r H.finite) (fun _ => zero_le)
    (fun i => (Reading.Settles.bound ha i).trans (Reading.control hv i))

end Katznelson.Limit
end
