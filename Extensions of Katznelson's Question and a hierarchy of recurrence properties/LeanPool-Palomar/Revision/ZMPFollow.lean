module
public import Revision.ZMBases
public import Revision.AProbes

/-! A bounded continuous scalar transformation of a quiet vector is again quiet. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
theorem follows_quiet {u : P.X → ℝ} {x : P.H} (h : x =ᵐ[P.μ] u)
    (hm : Measurable u) (hb : ∃ c : ℝ, ∀ a, ‖u a‖ ≤ c) (hu : Follows V P u) :
    Quiet V P x := by
  obtain ⟨c,hc⟩ := hb
  intro n hn
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨ψ,hψ⟩ := hu n hn φ hφ
  refine ⟨ψ,?_⟩
  let a := fun i => b (n (φ (ψ i)))
  have ht : Tendsto (fun i => dist (P.U (a i) x) x ^ 2) atTop (𝓝 0) := by
    simp_rw [gap h]
    rw [← integral_zero P.X ℝ (μ:=P.μ)]
    apply tendsto_integral_of_dominated_convergence (fun _ => (c+c)^2)
    · exact fun i => (((hm.comp (P.mp _).measurable).sub hm).pow_const 2).aestronglyMeasurable
    · exact integrable_const _
    · intro i
      filter_upwards with z
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hc _) (hc _))) 2
    filter_upwards [hψ] with z hz
    simpa using (hz.sub (tendsto_const_nhds (x:=u z))).pow 2
  exact tendsto_iff_dist_tendsto_zero.mpr (by
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using ht.sqrt)

theorem observed_quiet {u : P.X → ℝ} {x : P.H} (h : x =ᵐ[P.μ] u)
    (hx : Quiet V P x) : Follows V P u := by
  intro n hn f hf
  obtain ⟨ψ,_,hψ⟩ := (tendstoInMeasure_of_tendsto_Lp ((hx n hn).comp hf)).exists_seq_tendsto_ae
  have he (i : ℕ) := (P.u_ae (b (n (f (ψ i)))) x).trans
    (h.comp_tendsto (P.mp _).quasiMeasurePreserving.tendsto_ae)
  refine ⟨ψ,?_⟩
  filter_upwards [hψ,ae_all_iff.mpr he,h] with z hz he' hu
  rw [hu] at hz
  exact hz.congr (fun i => he' i)
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
