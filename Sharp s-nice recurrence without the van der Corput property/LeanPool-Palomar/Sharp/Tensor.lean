module

public import Sharp.Incidence
public import Sharp.Block

/-! # Jensen and Cartesian powers, simultaneously for all ambient groups -/

@[expose] public section

noncomputable section
open Finset MeasureTheory Real

namespace Sharp

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cartesian_events {I : Type*} {U : I → Set Ω} (hm : ∀ v, MeasurableSet (U v))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    ∃ (Y : Type u) (_m : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (V : I → Set Y), (∀ v, MeasurableSet (V v)) ∧
      (∀ v, ν.real (V v) = μ.real (U v) ^ k) ∧
      ∀ v w, ν.real (V v ∩ V w) = μ.real (U v ∩ U w) ^ k := by
  induction k with
  | zero => exact ⟨Ω,_,μ,inferInstance,fun _ => Set.univ,by simp⟩
  | succ k ih =>
    obtain ⟨Y,m,ν,hν,V,hv,hv',hv''⟩ := ih
    refine ⟨Y × Ω,_,ν.prod μ,inferInstance,fun v => V v ×ˢ U v,fun v => (hv v).prod (hm v),
      fun v => ?_,fun v w => ?_⟩
    · rw [measureReal_prod_prod,hv',pow_succ]
    · rw [Set.prod_inter_prod,measureReal_prod_prod,hv'',pow_succ]

theorem Block.test (b : Block) {U : Cube b.n → Set Ω} {a M : ℝ}
    (hm : ∀ v, MeasurableSet (U v)) (ha : ∀ v, μ.real (U v) = a)
    (he : ∀ u v, distH u v = b.d → μ.real (U u ∩ U v) ≤ M) :
    2 ^ (1-b.p) * a ^ b.p - b.err ≤ M := by
  let f := fun x => dens (incidence U x)
  obtain ⟨hf,heq⟩ := incidence_integral hm ha
  obtain ⟨hg,hg'⟩ := edge_integral b.dn.le hm he
  have hc : Continuous (fun x : ℝ => x^b.p) :=
    continuous_id.rpow_const (fun _ => Or.inr b.pos.le)
  have hi : Integrable (fun x => (f x)^b.p) μ := by
    apply (integrable_const (1:ℝ)).mono' (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (dens_nn _) _)]
    exact Real.rpow_le_one (dens_nn _) (dens_le _) b.pos.le
  have hj : (∫ x, f x ∂μ) ^ b.p ≤ ∫ x, f x ^ b.p ∂μ :=
    (convexOn_rpow b.ge_one).map_integral_le hc.continuousOn isClosed_Ici
      (ae_of_all _ fun x => dens_nn _) hf hi
  change (∫ x, f x ∂μ) = a at heq
  rw [heq] at hj
  have h := integral_mono ((hi.const_mul ((2:ℝ)^(1-b.p))).sub (integrable_const b.err)) hg
    (show (fun x => (2:ℝ)^(1-b.p) * f x ^ b.p - b.err) ≤ _ from
      fun x => b.lower (incidence U x))
  simp only [Pi.sub_apply,integral_sub (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hj (by positivity)) le_rfl).trans (h.trans hg')

/-- The tensor estimate of Proposition 2.2 in event form. -/
theorem Block.tensor (b : Block) {U : Cube b.n → Set Ω} {a M : ℝ}
    (hm : ∀ v, MeasurableSet (U v)) (ha : ∀ v, μ.real (U v) = a)
    (he : ∀ u v, distH u v = b.d → μ.real (U u ∩ U v) ≤ M)
    (k : ℕ) :
    2 ^ (1-b.p) * a ^ ((k:ℝ)*b.p) - b.err ≤ M^k := by
  have ha' : 0 ≤ a := by rw [← ha 0]; exact measureReal_nonneg
  obtain ⟨Y,m,ν,hν,V,hv,hv',hv''⟩ := cartesian_events hm μ k
  rw [Real.rpow_natCast_mul ha']
  apply b.test (μ := ν) hv
  · intro v
    rw [hv', ha]
  · intro u v huv
    rw [hv'']
    exact pow_le_pow_left₀ measureReal_nonneg (he u v huv) _

end Sharp
