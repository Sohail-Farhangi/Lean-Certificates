module
public import Revision.Mean

/-! One precision controls every translated test, including the errors of the coupling. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


theorem law_right {G : Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] : (law (G:=G)).IsMulRightInvariant := by
  have : (law (G:=G)).IsHaarMeasure := by unfold law; infer_instance
  constructor
  intro z
  let μ : Measure G := law
  have hg : Measurable (fun x : G => x*z) := measurable_id.mul measurable_const
  have h₁ : IsProbabilityMeasure (μ.map (· * z)) := ⟨by rw [Measure.map_apply hg MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have h₂ : μ.IsHaarMeasure := this
  have he := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * z)) μ
  have hh := congrArg (fun ν : Measure G => ν Set.univ) he
  simp only [Measure.smul_apply,measure_univ,ENNReal.smul_def,smul_eq_mul,mul_one,ENNReal.one_eq_coe] at hh
  exact he.trans (by rw [← hh,one_smul])

variable {X : Type} [MetricSpace X] [CompactSpace X]

def Tests (F : C(X,ℝ)) (δ ε : ℝ) :=
  (∀ x y, dist x y < 2*δ → |F x - F y| ≤ ε/2) ∧ δ*(2*‖F‖) ≤ ε/2

theorem precision (L : Finset C(X,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ F ∈ L, Tests F δ ε := by
  have hs : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ F ∈ L, Tests F δ ε := by
    rw [eventually_all_finset]
    intro F _
    obtain ⟨b,hb,h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε/2) (by positivity)
    have hu : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*(2*‖F‖) < ε/2 := by
      have hcon : ContinuousWithinAt (fun δ : ℝ => δ*(2*‖F‖)) (Set.Ioi 0) 0 := by fun_prop
      exact hcon.eventually (gt_mem_nhds (by simpa using half_pos he))
    filter_upwards [hu,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hb))] with δ hδ hg
    refine ⟨fun x y hxy => ?_,hδ.le⟩
    change δ < b/2 at hg
    rw [← Real.dist_eq]
    exact (h (hxy.trans (by linarith))).le
  exact (eventually_mem_nhdsWithin.and hs).exists

theorem precision_mean {m : ℕ} (hm : 0 < m) {F : C(Spin,ℝ)} {δ ε : ℝ}
    (ht : Tests F δ ε) (he : 0 < ε) {f : Fin m → Spin} (hc : Coupled law f δ δ)
    (a b : Spin) (u : Fin m → Spin) (hu : ∀ i, dist (u i) (a * f i * b) ≤ δ) :
    |mean (fun i => F (u i)) - ∫ z, F z ∂law| ≤ ε := by
  have : (law (G:=Spin)).IsMulRightInvariant := law_right
  have hb (z : Spin) : |F z| ≤ ‖F‖ := F.norm_coe_le_norm z
  have hi : (∫ z, F (a*z*b) ∂law) = ∫ z, F z ∂law := by
    rw [integral_mul_left_eq_self (fun z => F (z*b)),integral_mul_right_eq_self]
  rw [← hi]
  refine (coupled_bound hm hc _ (fun z => F (a*z*b)) (by fun_prop)
    (fun _ => hb _) (fun _ => hb _) (half_pos he).le ?_).trans (by linarith [ht.2])
  intro i y hy
  apply ht.1
  apply (dist_triangle _ (a * f i * b) _).trans_lt
  rw [FiniteRotation.spin_right,FiniteRotation.spin_left]
  linarith [hu i]

end Katznelson.Sampler
end
