module
public import Katznelson.ReadTail

/-! Summable trigger bounds and stopping of the carries suffice for profile stabilization and invariance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {b : ℕ → X → Profile} {μ : ProbabilityMeasure X}

theorem control {δ : ℕ → ℝ≥0∞}
    (h : ∀ i, (μ : Measure X) {x | b i x ≠ b (i+1) x} ≤ δ i) (i : ℕ) :
    (μ : Measure X) (stableFrom b i)ᶜ ≤ ∑' n, δ (n+i) := by
  let B (n : ℕ) := {x | b (n+i) x ≠ b (n+i+1) x}
  refine (measure_mono ?_).trans ((measure_iUnion_le B).trans
    (ENNReal.tsum_le_tsum (fun n => h (n+i))))
  intro x hx
  by_contra he
  apply hx
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have e : b k x = b (k+1) x := by
      by_contra hne
      exact he (mem_iUnion.mpr ⟨k-i,by simpa [B,Nat.sub_add_cancel hk] using hne⟩)
    exact e.symm.trans ih

variable [TopologicalSpace X] {T : System X}

theorem fixed_tail
    (h : ∀ j : ℤ, Tendsto (fun i => (μ : Measure X)
      {x | ∃ n ≥ i, b n (T j x) ≠ b n x}) atTop (𝓝 0)) :
    FixedTail b T μ := by
  intro j
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds (h j) ?_)
  filter_upwards with i
  apply measure_mono
  intro x hx
  by_contra he
  apply hx
  filter_upwards [eventually_ge_atTop i] with n hn
  exact Classical.byContradiction (fun h' => he ⟨n,hn,h'⟩)


variable [BorelSpace X]
    {P : Lens X} {D : Archive} {L : ℕ → ℕ} {S : Set Profile}

theorem assemble (W : Reader P T D L)
    (cont : ∀ i, Continuous (W.b i)) (inside : ∀ i x, W.b i x ∈ S)
    (unif : ∀ μ, T.InvariantLaw μ → W.Uniform μ)
    (δ : ℕ → ℝ≥0∞) (summable : ∑' i, δ i ≠ ∞)
    (bound : ∀ μ, T.InvariantLaw μ → ∀ i, (μ : Measure X) {x | W.b i x ≠ W.b (i+1) x} ≤ δ i)
    (stop : ∀ μ, T.InvariantLaw μ → FixedTail W.b T μ)
    (unique : ∀ p ∈ S, ∀ μ ν, T.InvariantLaw μ → T.InvariantLaw ν →
      Settles W.b p μ → Settles W.b p ν → μ = ν) :
    Nonempty (Labels W S) := by
  refine ⟨{
    γ i := ∑' k, δ (k+i)
    decay := ENNReal.tendsto_sum_nat_add δ summable
    cont := cont
    uniform := unif
    assigned := ?_
    unique := ?_ }⟩
  · intro μ he
    have h := control (bound μ he.1)
    have h' := ae_stable (ENNReal.tendsto_sum_nat_add δ summable) h
    obtain ⟨p,hp,hs⟩ := eventual_label cont inside he h' (stop _ he.1)
    exact ⟨p,hp,he.1,fun i => (hs.bound i).trans (h i)⟩
  · intro p hp μ ν hm hn
    exact unique p hp μ ν hm.1 hn.1
      (fixed_profile (ENNReal.tendsto_sum_nat_add δ summable) (control (bound μ hm.1)) hm.2)
      (fixed_profile (ENNReal.tendsto_sum_nat_add δ summable) (control (bound ν hn.1)) hn.2)

end Katznelson.Reading
end
