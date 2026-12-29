module
public import Covers.Directed

/-! Separate summable bounds are enough. Delay each test before using the common-cost lemma. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] {T : System X}

theorem separate_tests {E : ℕ → ℕ → Set X} (ho : ∀ j i, IsOpen (E j i))
    {η : ℕ → ℕ → ℝ≥0∞} (hη : ∀ j, ∑' i, η j i ≠ ∞) {ρ : ProbabilityMeasure X}
    (hi : T.InvariantLaw ρ) (h : ∀ j i, (ρ : Measure X) (E j i) ≤ η j i) :
    ∃ μ, T.ErgodicLaw μ ∧ ∀ j, Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  choose N hN using fun j => ((ENNReal.tendsto_sum_nat_add (η j) (hη j)).eventually
    (gt_mem_nhds (weight_pos j))).exists
  let δ (i : ℕ) := ∑' j, η j (i + N j)
  have hf : ∑' i, δ i ≠ ∞ := by
    unfold δ
    rw [ENNReal.tsum_comm]
    exact ne_top_of_le_ne_top (show ∑' j, testWeight j ≠ ∞ by
      unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num)
      (ENNReal.tsum_le_tsum fun j => (hN j).le)
  obtain ⟨μ,he,hμ⟩ := System.ergodic_tests (E := fun j i => E j (i + N j))
    (fun j i => ho _ _) hf hi fun j i => (h j _).trans
      (ENNReal.le_tsum (f := fun k => η k (i + N k)) j)
  exact ⟨μ,he,fun j => (tendsto_add_atTop_iff_nat (N j)).mp (hμ j)⟩

end Katznelson.Eleven
end
