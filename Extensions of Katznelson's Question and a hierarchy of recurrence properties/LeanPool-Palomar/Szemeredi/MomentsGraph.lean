module

public import Szemeredi.MomentsFace

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

/-! ## Scalar graph limits for elimination of a maximal node

A test consists of an observation on the other nodes at finite times and
its interpretation on the joint graph. The finite-time version must be
readable from the old other nodes alone. -/

structure Test (S : Type*) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  bound : ℝ
  old : S → H μ
  obs : H μ
  oldBound : ∀ s, Bdd bound (old s)
  obsBound : Bdd bound obs

namespace Test

def times (t u : Test S μ) : Test S μ where
  bound := t.bound * u.bound
  old s := weight (t.oldBound s) (u.old s)
  obs := weight t.obsBound u.obs
  oldBound s := prod_bdd (weight_prod _ _) (t.oldBound s) (u.oldBound s)
  obsBound := prod_bdd (weight_prod _ _) t.obsBound u.obsBound

theorem old_times (t u : Test S μ) (s : S) :
    Product ((t.times u).old s) (t.old s) (u.old s) := weight_prod _ _

theorem obs_times (t u : Test S μ) :
    Product (t.times u).obs t.obs u.obs := weight_prod _ _

end Test

variable (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ν)
  (hR : ∀ s, MeasurePreserving (R s) ν ν)

/-- Scalar graph convergence of a single entire face against all the other
nodes. K records the full input, Y the remaining old nodes, and L all the
remaining old and new nodes. Tests in L must separate its conditional means. -/
structure Graph (q : Ultrafilter S) (hY : Y ≤ mo) (hL : L ≤ mo) (hK : K ≤ mo) where
  oldLe : Y ≤ K
  faceLe : mx.comap x ≤ K
  retain : Y ≤ L
  tests : Set (Test S μ)
  closed : ∀ t ∈ tests, ∀ u ∈ tests, t.times u ∈ tests
  other : ∀ t ∈ tests, ∀ s, AEStronglyMeasurable[Y] (t.old s) μ
  obs : ∀ t ∈ tests, AEStronglyMeasurable[L] t.obs μ
  separate : ∀ a b : H μ, (∀ t ∈ tests, ⟪a, t.obs⟫ = ⟪b, t.obs⟫) →
    Q hL a = Q hL b
  limit : ∀ t ∈ tests, ∀ a : H μ, AEStronglyMeasurable[K] a μ → ∀ e : H ν,
    Tendsto (fun s => ⟪a, weight (t.oldBound s) (pull hx (U (hR s) e))⟫)
      q (𝓝 ⟪a, weight t.obsBound (pull hy e)⟫)

variable {hx hy hR} {hY : Y ≤ mo} {hL : L ≤ mo} {hK : K ≤ mo}
  (G : Graph hx hy hR q hY hL hK)

variable [IsProbabilityMeasure μ]

def unitVec (μ : Measure Ω) [IsProbabilityMeasure μ] : H μ := Lp.const 2 μ 1

theorem unit_ae : (unitVec μ : Ω → ℝ) =ᵐ[μ] (fun _ => 1) :=
  Lp.coeFn_const 2 μ (1 : ℝ)

theorem unit_base : AEStronglyMeasurable[Y] (unitVec μ) μ :=
  aestronglyMeasurable_const.congr unit_ae.symm

theorem inner_unit_weight {a : H μ} {B : ℝ} (ha : Bdd B a) (b : H μ) :
    ⟪unitVec μ, weight ha b⟫ = ⟪b, a⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_prod ha b, unit_ae (μ := μ)] with z hz ht
  rw [ht, hz, Pi.mul_apply, Real.inner_apply, Real.inner_apply, one_mul, mul_comm]

theorem inner_weights {a b c d e f : H μ} {A B C : ℝ}
    (ha : Bdd A a) (hb : Bdd B b) (hc : Bdd C c)
    (h : Product c a b) (k : Product f d e) :
    ⟪weight ha d, weight hb e⟫ = ⟪unitVec μ, weight hc f⟫ := by
  rw [inner_unit_weight, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_prod ha d, weight_prod hb e, h, k] with z hz ht hu hv
  rw [hz, ht, hu, hv, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    Real.inner_apply, Real.inner_apply]
  ring

namespace Graph

include G

theorem limit_new (t : Test S μ) (ht : t ∈ G.tests) (e : H ν) :
    Tendsto (fun s => ⟪pull hx (U (hR s) e), t.old s⟫) q (𝓝 ⟪pull hy e, t.obs⟫) := by
  simpa only [inner_unit_weight] using G.limit t ht (unitVec μ) unit_base e

theorem limit_pair (t u : Test S μ) (ht : t ∈ G.tests) (hu : u ∈ G.tests)
    {e : H ν} {B : ℝ} (he : Bdd B e) (f : H ν) :
    Tendsto (fun s => ⟪weight (t.oldBound s) (pull hx (U (hR s) e)),
        weight (u.oldBound s) (pull hx (U (hR s) f))⟫)
      q (𝓝 ⟪weight t.obsBound (pull hy e), weight u.obsBound (pull hy f)⟫) := by
  let g := weight he f
  have hg : Product g e f := weight_prod _ _
  have h := G.limit (t.times u) (G.closed t ht u hu) (unitVec μ) unit_base g
  rw [inner_weights _ _ (t.times u).obsBound (t.obs_times u) (pull_prod hy hg)]
  exact h.congr' (Eventually.of_forall fun s =>
    (inner_weights _ _ ((t.times u).oldBound s) (t.old_times u s)
      (pull_prod hx (hg.shift (hR s)))).symm)

variable [IsProbabilityMeasure ν]

theorem limit_old (t : Test S μ) (ht : t ∈ G.tests)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) :
    Tendsto (fun s => ⟪a, t.old s⟫) q (𝓝 ⟪a, t.obs⟫) := by
  have h (u : Ω → X) (hu : MeasurePreserving u μ ν) :
      pull hu (unitVec ν) = unitVec μ := by
    apply Lp.ext
    exact ((pull_ae hu _).trans (hu.quasiMeasurePreserving.ae_eq_comp unit_ae)).trans
      unit_ae.symm
  have he (s : S) : U (hR s) (unitVec ν) = unitVec ν := by
    apply Lp.ext
    exact ((U_ae (hR s) _).trans
      ((hR s).quasiMeasurePreserving.ae_eq_comp unit_ae)).trans unit_ae.symm
  have hw {b : H μ} {B : ℝ} (hb : Bdd B b) : weight hb (unitVec μ) = b := by
    apply Lp.ext
    filter_upwards [weight_prod hb (unitVec μ), unit_ae (μ := μ)] with x hx' hx''
    rw [hx', Pi.mul_apply, hx'', mul_one]
  simpa only [he, h, hw] using G.limit t ht a ha (unitVec ν)

/-- Other outputs asymptotically use only other old inputs. This preserves
the conditional law of the old node even after conditioning on those outputs. -/
theorem fresh_old {hm : m ≤ mx} (hf : Fresh hx hm hY) :
    Fresh hx hm hL := by
  intro e
  rw [← hf e]
  have hmeas := pull_base hx e
  have hmeas' := Q_base hY (pull hx e)
  have h := G.separate (pull hx e) (Q hY (pull hx e)) (by
    intro t ht
    have h₁ := G.limit_old t ht (hmeas.mono G.faceLe)
    have h₂ := G.limit_old t ht (hmeas'.mono G.oldLe)
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall
      fun s => innerQ_of_base hY _ (G.other t ht s))))
  rw [Q_fix hL (hmeas'.mono G.retain)] at h
  exact h

end Graph

theorem bdd_norm {a : H μ} {B : ℝ} (ha : Bdd B a) :
    ‖a‖ ≤ B * ‖unitVec μ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ha, unit_ae (μ := μ)] with ω h₁ h₂
  rw [h₂, norm_one, mul_one]
  exact h₁

namespace Graph
attribute [local instance] Ultrafilter.mul
variable [IsProbabilityMeasure ν]

include G

/-- The convergence of all graph tests implies the output conditional
expectation identity, on the recoverable factor. -/
theorem fresh_recoverable [Semigroup S] {hm : m ≤ mx}
    (hf : Fresh hx hm hY) (hout : m.comap y ≤ L) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hm)
    {e : H ν} (he : Recoverable (m := m) hR q e) :
    Q hL (pull hy e) = pull hy (Q hm e) := by
  have h := G.separate (pull hy e) (pull hy (Q hm e)) (by
    intro t ht
    have h₁ := (G.limit_new t ht e).sub (G.limit_new t ht (Q hm e))
    have h₂ := (recoverable_commutes hm hR q hq hmul hb he).mul_const
      (t.bound * ‖unitVec μ‖)
    rw [zero_mul] at h₂
    have h₃ : Tendsto (fun s => ⟪pull hx (U (hR s) e), t.old s⟫ -
        ⟪pull hx (U (hR s) (Q hm e)), t.old s⟫) q (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h₂
      rw [sub_zero, ← innerQ_of_base hY _ (G.other t ht s), hf, ← inner_sub_left,
        ← map_sub, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(pull hx).norm_map]
      exact mul_le_mul_of_nonneg_left (bdd_norm (t.oldBound s)) (norm_nonneg _)
    exact sub_eq_zero.mp (tendsto_nhds_unique h₁ h₃))
  rw [Q_fix hL ((pull_sub hy (Q_base hm e)).mono hout)] at h
  exact h

/-- A redraw over the output recoverable label is a truly fresh sample
given the old and new other nodes. -/
theorem fresh_redraw [Semigroup S] {hm : m ≤ mx}
    (hf : Fresh hx hm hY) (hout : m.comap y ≤ L) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hm)
    {y' : Ω → X} (hy' : MeasurePreserving y' μ ν)
    (hdraw : ∀ a : H ν, Q hL (pull hy' a) =
      Q hL (pull hy (Q (factor_le hR q hm) a))) (a : H ν) :
    Q hL (pull hy' a) = pull hy (Q hm a) := by
  have hrec : Recoverable (m := m) hR q (Q (factor_le hR q hm) a) :=
    (recoverable_iff hR q hm _).mpr (mem_lpMeas_iff_aestronglyMeasurable.mpr (Q_base _ _))
  rw [hdraw, G.fresh_recoverable hf hout hq hmul hb hrec,
    Q_tower hm _ (base_le_factor hR q hm)]

end Graph
end Szemeredi.Moments
