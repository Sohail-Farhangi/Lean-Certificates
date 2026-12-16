module
public import Katznelson.Empirical
public import Katznelson.Gaps

/-! Uniform convergence of empirical laws, allowing arbitrary starting points. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open scoped BoundedContinuousFunction
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X]

theorem uniform_laws {T : System X} {μ : ProbabilityMeasure X}
    (hu : ∀ ν, T.InvariantLaw ν → ν = μ)
    {V : Set (ProbabilityMeasure X)} (hv : V ∈ 𝓝 μ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, T.orbitLaw (point x) n ∈ V := by
  by_contra h
  have bad : ∀ N : ℕ, ∃ m ≥ N, ∃ x : X, T.orbitLaw (point x) m ∉ V := by
    intro N
    obtain ⟨m,hm,he⟩ := frequently_atTop.mp (not_eventually.mp h) N
    exact ⟨m,hm,not_forall.mp he⟩
  choose φ hφ hbad using bad
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have select (m : ℕ) : ∃ x : X,
      (∃ i, φ i = m) → T.orbitLaw (point x) m ∉ V := by
    by_cases e : ∃ i, φ i = m
    · obtain ⟨i,rfl⟩ := e
      obtain ⟨x,hx⟩ := hbad i
      exact ⟨x,fun _ => hx⟩
    · exact ⟨Classical.arbitrary X,fun he => (e he).elim⟩
  choose y hy using select
  obtain ⟨ν,_,ψ,hψ,hν⟩ := isCompact_univ.tendsto_subseq
    (x := fun i => T.orbitLaw (point (y (φ i))) (φ i)) (fun _ => mem_univ _)
  have eq := hu ν (T.weak_invariant (fun m => point (y m))
    (ht.comp hψ.tendsto_atTop) hν)
  subst ν
  obtain ⟨n,hn⟩ := (hν.eventually (show ∀ᶠ u in 𝓝 μ, u ∈ V from hv)).exists
  exact hy (φ (ψ n)) ⟨ψ n,rfl⟩ hn

omit [Nonempty X] in
theorem empirical_value (T : System X) (g : X →ᵇ ℝ) (n : ℕ) (x : X) :
    (∫ z, g z ∂(T.orbitLaw (point x) n : Measure X)) =
      ((n : ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), g (T i x) := by
  unfold System.orbitLaw
  rw [mix_integral, Finset.card_range, Nat.cast_add, Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [System.translates,point_map (T.cont _).measurable]
  exact integral_dirac _ _


theorem uniform_sums {T : System X} {μ : ProbabilityMeasure X}
    (hu : ∀ ν, T.InvariantLaw ν → ν = μ)
    (g : X →ᵇ ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X,
      |((n : ℝ)+1)⁻¹ * (∑ i ∈ Finset.range (n+1), g (T i x)) -
        ∫ z, g z ∂(μ : Measure X)| < ε := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto (fun v : ProbabilityMeasure X => v) (𝓝 μ) (𝓝 μ) from tendsto_id) g
  have hv := Metric.tendsto_nhds.mp h ε he
  filter_upwards [uniform_laws hu hv] with n hn
  intro x
  have hx := hn x
  rw [← empirical_value,← Real.dist_eq]
  exact hx

end Katznelson.Paper
end
