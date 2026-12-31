module

public import PCoeff.NearbyLaw
public import PCoeff.NearbyWall

/-! # One mixing weight and one nonconcentration threshold for arbitrary perturbations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Nearby
open PMix.Window BoundedContinuousFunction
variable {X ι : Type*} [Fintype ι] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (L : WalkLaw ι X)

variable {Y : Type*} [MetricSpace Y]

theorem robust {K : Set Y} (hK : IsCompact K) (f : Y → X → ℝ)
    (hf : Continuous (Function.uncurry f))
    (hn : ∀ μ : ProbabilityMeasure X, L.push μ = μ →
      ∀ y ∈ K, (μ : Measure X) {x | f y x = 0} = 0)
    {c : ℝ} (hc : 0 ≤ c) (ht : c < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ μ ν : ProbabilityMeasure X,
      Blend L ρ μ ν → ∀ y ∈ K, c < (μ : Measure X).real {x | ε ≤ |f y x|} := by
  by_contra! he
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hu : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb (n : ℕ) := he (r n / 2) (half_pos (hr n)) (by
    unfold r
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]) (r n) (hr n)
  choose μ ν hμ y hy hy' using hb
  obtain ⟨z,hz,φ,hφ,hyφ⟩ := hK.tendsto_subseq hy
  obtain ⟨⟨a,b⟩,ψ,hψ,hj⟩ := CompactSpace.tendsto_subseq
    (fun n ↦ (μ (φ n),ν (φ n)))
  have hv := hu.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hh := hv.div_const 2
  rw [zero_div] at hh
  have hl := limit L hj.fst_nhds hj.snd_nhds hh (fun n ↦ hμ (φ (ψ n)))
  have ha : ∀ᵐ x ∂(a : Measure X), f z x ≠ 0 :=
    ae_iff.mpr (by simpa using hn a hl z hz)
  have hw : ∀ᵐ x ∂(a : Measure X), ∀ᶠ n in atTop, x ∈ {x | r n < |f z x|} := by
    filter_upwards [ha] with x hx
    exact hu.eventually (gt_mem_nhds (abs_pos.mpr hx))
  obtain ⟨j,hj'⟩ := eventually_full hw ht
  have hg : IsOpen {x | r j < |f z x|} :=
    isOpen_lt continuous_const (hf.comp (continuous_const.prodMk continuous_id)).abs
  obtain ⟨n,h₁,h₂⟩ := ((open_floor hj.fst_nhds hg hc hj').and
    (wall f hf (hyφ.comp hψ.tendsto_atTop) hv (hr j))).exists
  exact h₁.not_ge ((measureReal_mono h₂ (measure_ne_top _ _)).trans (hy' (φ (ψ n))))

end Nearby

end PMix.Fixed
