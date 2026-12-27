module

public import Szemeredi.Recoverable
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## A section on an entire face

Pullback by a measure-preserving observation is an L² isometry. Its adjoint
is the section obtained by integrating out all variables other than that
observation. Both are constructed for arbitrary probability spaces. -/

theorem innerQ (hY : Y ≤ mo) (a b : H μ) :
    ⟪Q hY a, b⟫ = ⟪a, Q hY b⟫ :=
  inner_condExpL2_left_eq_right (𝕜 := ℝ) hY

theorem innerQ_of_base (hY : Y ≤ mo) (a : H μ) {b : H μ}
    (hb : AEStronglyMeasurable[Y] b μ) : ⟪Q hY a, b⟫ = ⟪a, b⟫ :=
  inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hY a b hb

theorem Q_fix (hY : Y ≤ mo) {a : H μ} (ha : AEStronglyMeasurable[Y] a μ) :
    Q hY a = a := by
  apply ext_inner_left ℝ
  intro v
  rw [← innerQ, innerQ_of_base hY v ha]

theorem Q_tower (hY : Y ≤ mo) (hL : L ≤ mo) (h : Y ≤ L) (a : H μ) :
    Q hY (Q hL a) = Q hY a := by
  apply ext_inner_right ℝ
  intro v
  rw [innerQ, innerQ_of_base hL a ((Q_base hY v).mono h), innerQ]

variable (hx : MeasurePreserving x μ ν)

def pull : H ν →ₗᵢ[ℝ] H μ := Lp.compMeasurePreservingₗᵢ ℝ x hx

theorem pull_ae (a : H ν) : pull hx a =ᵐ[μ] a ∘ x :=
  Lp.coeFn_compMeasurePreserving a hx

theorem pull_base (a : H ν) : AEStronglyMeasurable[mx.comap x] (pull hx a) μ :=
  ⟨a ∘ x, (Lp.stronglyMeasurable a).comp_measurable (comap_measurable x),
    pull_ae hx a⟩

theorem pull_sub {a : H ν} (ha : AEStronglyMeasurable[m] a ν) :
    AEStronglyMeasurable[m.comap x] (pull hx a) μ :=
  ⟨ha.mk a ∘ x, ha.stronglyMeasurable_mk.comp_measurable (comap_measurable x),
    (pull_ae hx a).trans (hx.quasiMeasurePreserving.ae_eq_comp ha.ae_eq_mk)⟩

theorem pull_bdd {a : H ν} {B : ℝ} (ha : Bdd B a) : Bdd B (pull hx a) := by
  filter_upwards [pull_ae hx a, hx.quasiMeasurePreserving.ae ha] with y hy hz
  rw [hy]
  exact hz

theorem of_pull_bdd {a : H ν} {B : ℝ} (ha : Bdd B (pull hx a)) : Bdd B a := by
  have hm : MeasurableSet {t | ‖a t‖ ≤ B} :=
    measurableSet_le (Lp.stronglyMeasurable a).measurable.norm measurable_const
  have h : ∀ᵐ y ∂μ, ‖a (x y)‖ ≤ B := by
    filter_upwards [pull_ae hx a, ha] with y hy hz
    rwa [hy] at hz
  have := (ae_map_iff hx.measurable.aemeasurable hm).mpr h
  rwa [hx.map_eq] at this

theorem pull_prod {z a b : H ν} (hz : Product z a b) :
    Product (pull hx z) (pull hx a) (pull hx b) := by
  filter_upwards [pull_ae hx z, pull_ae hx a, pull_ae hx b,
    hx.quasiMeasurePreserving.ae_eq_comp hz] with y hy ha hb ht
  rw [Pi.mul_apply, hy, ha, hb]
  exact ht

theorem pull_exists {z : H μ} (hz : AEStronglyMeasurable[mx.comap x] z μ) :
    ∃ a : H ν, pull hx a = z := by
  obtain ⟨g, hg, he⟩ := hz.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hz' : (z : Ω → ℝ) =ᵐ[μ] g ∘ x := he ▸ hz.ae_eq_mk
  have hmem : MemLp g 2 ν := by
    rw [← hx.map_eq, memLp_map_measure_iff hg.aestronglyMeasurable hx.measurable.aemeasurable]
    exact (Lp.memLp z).ae_eq hz'
  refine ⟨hmem.toLp _, Lp.ext ?_⟩
  exact ((pull_ae hx _).trans (hx.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp)).trans
    hz'.symm

/-- Integrate a graph observation over all variables given its entire face. -/
def collapse : H μ →ₗ[ℝ] H ν where
  toFun a := (pull_exists hx (Q_base hx.measurable.comap_le a)).choose
  map_add' a b := by
    apply (pull hx).injective
    rw [map_add (pull hx), (pull_exists hx (Q_base hx.measurable.comap_le (a + b))).choose_spec,
      (pull_exists hx (Q_base hx.measurable.comap_le a)).choose_spec,
      (pull_exists hx (Q_base hx.measurable.comap_le b)).choose_spec, map_add]
  map_smul' r a := by
    apply (pull hx).injective
    rw [map_smul (pull hx), (pull_exists hx (Q_base hx.measurable.comap_le (r • a))).choose_spec,
      (pull_exists hx (Q_base hx.measurable.comap_le a)).choose_spec, map_smul]
    rfl

theorem pull_collapse (a : H μ) :
    pull hx (collapse hx a) = Q hx.measurable.comap_le a :=
  (pull_exists hx (Q_base hx.measurable.comap_le a)).choose_spec

theorem collapse_pull (a : H ν) : collapse hx (pull hx a) = a := by
  apply (pull hx).injective
  rw [pull_collapse, Q_fix _ (pull_base hx a)]

theorem collapse_norm (a : H μ) : ‖collapse hx a‖ ≤ ‖a‖ := by
  rw [← (pull hx).norm_map, pull_collapse]
  exact Q_norm _ _

theorem inner_collapse (a : H μ) (b : H ν) : ⟪collapse hx a, b⟫ = ⟪a, pull hx b⟫ := by
  rw [← (pull hx).inner_map_map, pull_collapse, innerQ_of_base _ _ (pull_base hx _)]

/-- The old node is fresh given the other old nodes, relative to its strict parents. -/
def Fresh (hm : m ≤ mx) (hY : Y ≤ mo) : Prop :=
  ∀ a : H ν, Q hY (pull hx a) = pull hx (Q hm a)

theorem collapse_base {hm : m ≤ mx} {hY : Y ≤ mo} (hf : Fresh hx hm hY)
    {b : H μ} (hb : AEStronglyMeasurable[Y] b μ) :
    AEStronglyMeasurable[m] (collapse hx b) ν := by
  have h : collapse hx b = Q hm (collapse hx b) := by
    apply ext_inner_right ℝ
    intro v
    rw [innerQ, inner_collapse, inner_collapse, ← hf, ← innerQ, Q_fix _ hb]
  exact h.symm ▸ (Q_base hm (collapse hx b))

variable {a b c u v w z : H μ} {B D : ℝ}

theorem prod_unique (h : Product z a b) (k : Product w a b) : z = w :=
  Lp.ext (EventuallyEq.trans h (EventuallyEq.symm k))

theorem prod_bdd (hz : Product z a b) (ha : Bdd B a) (hb : Bdd D b) : Bdd (B * D) z := by
  filter_upwards [hz, ha, hb] with y hy hx hw
  rw [hy, Pi.mul_apply, norm_mul]
  exact mul_le_mul hx hw (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem prod_base (hz : Product z a b) (ha : AEStronglyMeasurable[Y] a μ)
    (hb : AEStronglyMeasurable[Y] b μ) : AEStronglyMeasurable[Y] z μ :=
  (ha.mul hb).congr (EventuallyEq.symm hz)

theorem prod_assoc (hz : Product z a b) (hw : Product w b c) (hu : Product u a w) :
    Product u z c := by
  filter_upwards [hz, hw, hu] with y hy hx ht
  rw [ht, Pi.mul_apply, Pi.mul_apply, hy, hx, Pi.mul_apply, Pi.mul_apply, mul_assoc]

theorem inner_prod (hz : Product z a b) (hw : Product w a c) : ⟪z, c⟫ = ⟪b, w⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz, hw] with t ht hs
  rw [ht, hs, Pi.mul_apply, Pi.mul_apply, Real.inner_apply, Real.inner_apply]
  ring

/-- Multiplication by an essentially bounded coefficient. -/
def weight (ha : Bdd B a) : H μ →ₗ[ℝ] H μ where
  toFun b := (exists_product ha b).choose
  map_add' b c := by
    apply Lp.ext
    filter_upwards [(exists_product ha (b + c)).choose_spec,
      Lp.coeFn_add (exists_product ha b).choose (exists_product ha c).choose,
      (exists_product ha b).choose_spec, (exists_product ha c).choose_spec,
      Lp.coeFn_add b c] with t ht hu hv hw hy
    rw [ht, hu, Pi.add_apply, hv, hw, Pi.mul_apply, hy, Pi.mul_apply, Pi.mul_apply,
      Pi.add_apply, mul_add]
  map_smul' r b := by
    apply Lp.ext
    filter_upwards [(exists_product ha (r • b)).choose_spec,
      Lp.coeFn_smul r (exists_product ha b).choose,
      (exists_product ha b).choose_spec, Lp.coeFn_smul r b] with t ht hu hv hw
    change _ = (r • (exists_product ha b).choose : H μ) t
    rw [ht, hu, Pi.smul_apply, hv, Pi.mul_apply, hw, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem weight_prod (ha : Bdd B a) (b : H μ) : Product (weight ha b) a b :=
  (exists_product ha b).choose_spec

theorem weight_norm (ha : Bdd B a) (b : H μ) : ‖weight ha b‖ ≤ B * ‖b‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weight_prod ha b, ha] with t ht h
  rw [ht, Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable [IsProbabilityMeasure μ]

theorem collapse_bdd (ha : Bdd B a) : Bdd B (collapse hx a) := by
  apply of_pull_bdd hx
  rw [pull_collapse]
  exact ha.cond _

theorem collapse_prod {e : H ν} (hz : Product z a (pull hx e)) (ha : Bdd B a) :
    Product (collapse hx z) (collapse hx a) e := by
  obtain ⟨u, hu⟩ := exists_product (collapse_bdd hx ha) e
  have h : collapse hx z = u := by
    apply (pull hx).injective
    rw [pull_collapse]
    have ht := (hz.comm.cond hx.measurable.comap_le (pull_base hx e)).comm
    rw [← pull_collapse hx a] at ht
    exact prod_unique ht (pull_prod hx hu)
  rw [h]
  exact hu

end Szemeredi.Moments
