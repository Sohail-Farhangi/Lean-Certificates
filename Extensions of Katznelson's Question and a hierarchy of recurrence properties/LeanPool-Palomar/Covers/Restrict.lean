module
public import Covers.ChartAt
public import Covers.Costs

/-! Forcing with separate budgets and arbitrary dilation, in the original system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

variable {D : ℕ → Archive} {L : ℕ → ℕ} {p : Profile}
    {ε : ℕ → ℕ → ℝ≥0∞}
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] [Nonempty X]

theorem ChartsAt.test {T : System X} (hd : ChartsAt D L ε p)
    (hf : ∀ u, ∑' i, ε u i ≠ ∞)
    {E : ℕ → ℕ → Set X} (ho : ∀ j i, IsOpen (E j i)) (ha : Avoids D L p T E) :
    ∃ μ, T.ErgodicLaw μ ∧ ∀ j, Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  obtain ⟨w⟩ := ‹Nonempty X›
  have get (n : ℕ) : ∃ ρ : ProbabilityMeasure X, ∀ j ≤ n, ∀ i ≤ n,
      (T.orbitLaw ρ n : Measure X) (E j i) ≤ ε (Nat.unpair j).1 i := by
    obtain ⟨η,d,h⟩ := hd (n+1) (by omega)
    exact d.start_by h T w E ha
  choose ρ hρ using get
  obtain ⟨limit,hi,φ,hφ,hw⟩ := T.weak_limit ρ
  apply separate_tests (η := fun j => ε (Nat.unpair j).1) ho (fun _ => hf _) hi
  intro j i
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (ho j i)).trans
  refine liminf_le_of_frequently_le ?_
  exact Eventually.frequently ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (max j i))).mono
    (fun n hn => hρ (φ n) j ((le_max_left _ _).trans hn) i ((le_max_right _ _).trans hn)))

theorem proposition22_2 (hd : ChartsAt D L ε p) (hf : ∀ u, ∑' i, ε u i ≠ ∞)
    (T : System X) (H : ℕ) :
    ∃ μ, T.ErgodicLaw μ ∧ Good (spread H D) T (gaps H L) p μ := by
  obtain ⟨b⟩ := rectangles X
  let E (j : ℕ) := bad (spread H D (Nat.unpair j).1) T p (gaps H L) b (Nat.unpair j).2
  obtain ⟨μ,he,ht⟩ := (hd.expand H).test hf (T := T) (E := E)
    (fun j => bad_open _ T p (gaps H L) b _) (fun j => bad_avoids _ T p (gaps H L) b _)
  refine ⟨μ,he,fun u => supports _ T p (gaps H L) b fun j => ?_⟩
  simpa only [E,Nat.unpair_pair] using ht (Nat.pair u j)

end Katznelson.Eleven
end
