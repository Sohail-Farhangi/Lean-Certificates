module
public import Katznelson.CutCount
public import Katznelson.CutMoment

/-! Convert finite statistical data into all the hypotheses on the invariant laws. The summability tests need no independence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {D : Archive} {L : ℕ → ℕ} {S : Set Profile}

structure Statistics (u : ℕ → Stream V) (S : Set Profile) : Prop where
  inside : ∀ i : ℕ, ∀ᶠ n in atTop, ∀ t : ℤ, answer i (move V t (u n)) ∈ S
  digit_bounds : ∀ i z, Frequency (move V) u {x | digit i x = z} (V i : ℝ≥0∞)⁻¹
  jumps : ∃ r : ℕ → ℝ≥0∞, ∑' i, r i ≠ ∞ ∧
    ∀ i, Frequency (move V) u {x | answer i x ≠ answer (i+1) x} (r i)
  shifts : ∀ s : ℤ, ∃ r : ℕ → ℝ≥0∞, ∑' i, r i ≠ ∞ ∧
    ∀ i, Frequency (move V) u {x | answer i (move V s x) ≠ answer i x} (r i)
  predictions : ∀ F, Continuous F → Nonempty (Moment u F)

theorem labels [MeasurableSpace (Stream V)] [BorelSpace (Stream V)]
    (C : Model u) (W : Schedule D L u) (H : Statistics u S) (hS : IsClosed S) :
    Nonempty (Labels (W.reader C) S) := by
  have : MetrizableSpace (Stream V) := metric_stream
  have : CompactSpace (Stream V) := compact_stream
  obtain ⟨r,hr,hb⟩ := H.jumps
  refine Reading.assemble _ (fun i => (answer_cont i).comp continuous_subtype_val)
    (fun i x => C.pass (hS.preimage (answer_cont i)) (H.inside i) x)
    ?_ r hr ?_ ?_ ?_
  · intro μ hμ i z
    exact Core.visits hμ ((isOpen_discrete {z}).preimage (digit_cont i)) (H.digit_bounds i z)
  · intro μ hμ i
    exact Core.visits hμ (isOpen_ne_fun (answer_cont i) (answer_cont (i+1))) (hb i)
  · intro μ hμ s
    obtain ⟨c,hc,h⟩ := H.shifts s
    let A (i : ℕ) := {x : C.space | answer i (move V s x.val) ≠ answer i x.val}
    have hv (i : ℕ) : (μ : Measure C.space) (A i) ≤ c i :=
      Core.visits hμ (isOpen_ne_fun ((answer_cont i).comp ((move V).cont s))
        (answer_cont i)) (h i)
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hc (ENNReal.tsum_le_tsum hv))]
      with x hx
    filter_upwards [hx] with i hi
    exact not_not.mp hi
  intro p _ μ ν hm hn hp hq
  exact unique H.predictions hm hn hp hq

end Katznelson.Limit
end
