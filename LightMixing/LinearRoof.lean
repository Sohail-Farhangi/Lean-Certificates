module

public import LightMixing.MildExample
public import LightMixing.SharpExamples
public import LightMixing.Suspensions
public import LightMixing.ThreeIntervals
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.MetricSpace.Thickening
public import Mixing.FMZDisintegration
public import Mixing.FMZGeneration

@[expose] public section

/-! ## LightMixing.ExamplesFamilyEvent -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace Family
universe u
variable {G Z : Type*} [Group G] [MeasurableSpace Z] {T : Mixing.System G Z}
    {W V Y : Type u} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Y]
    {J : Mixing.System G W} {L : Mixing.System G Y} {R : Mixing.System G V}

/-- A measurable event carried by a factor disjoint from the target. -/
def Carried (J : Mixing.System G W) (T : Mixing.System G Z) (A : Set W) : Prop :=
  ∃ (V : Type u) (_ : MeasurableSpace V) (_ : StandardBorelSpace V) (R : Mixing.System G V),
    Mixing.Disjoint R T ∧ ∃ (f : FactorMap J R) (B : Set V), MeasurableSet B ∧ f.toFun ⁻¹' B = A

def Multiplies (L : Mixing.System G Y) (T : Mixing.System G Z) : Prop :=
  ∀ (V : Type u) [MeasurableSpace V] [StandardBorelSpace V] (R : Mixing.System G V),
    Mixing.Disjoint R T → ∀ η (h : IsJoining L R η), Mixing.Disjoint h.system T

def identityFactor (J : Mixing.System G W) : FactorMap J J :=
  ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩

theorem carried_univ [StandardBorelSpace W] : Carried J T univ := by
  obtain ⟨w,_⟩ := (show ∀ᵐ _ ∂J.measure, True from Eventually.of_forall fun _ ↦ trivial).exists
  let U : Mixing.System G W :=
    { measure := Measure.dirac w
      probability := inferInstance
      act := fun _ ↦ id
      act_one := rfl
      act_mul := fun _ _ ↦ rfl
      preserves := fun _ ↦ MeasurePreserving.id _ }
  have hd : Mixing.Disjoint U T := by
    intro q h
    let := h.probability
    have hp : ∀ᵐ z ∂q, z.1 = w := h.fst.quasiMeasurePreserving.ae
      (show ∀ᵐ x ∂Measure.dirac w, x = w by simp)
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.prod_prod,show U.measure = Measure.dirac w from rfl,Measure.dirac_apply' _ hA]
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw,Pi.one_apply,one_mul,
        ← h.snd.measure_preimage hB.nullMeasurableSet]
      apply measure_congr
      filter_upwards [hp] with z hz
      exact propext ⟨fun h ↦ h.2,fun h ↦ ⟨hz.symm ▸ hw,h⟩⟩
    · rw [Set.indicator_of_notMem hw,zero_mul]
      rw [← ae_eq_empty]
      filter_upwards [hp] with z hz
      exact propext (iff_false_intro fun h ↦ hw (hz ▸ h.1))
  have hm : MeasurePreserving (fun _ : W ↦ w) J.measure U.measure :=
    ⟨measurable_const,by simp [Measure.map_const,U]⟩
  exact ⟨W,inferInstance,inferInstance,U,hd,⟨_,hm,fun _ ↦ rfl⟩,univ,MeasurableSet.univ,
    preimage_univ⟩

theorem carried_inter [StandardBorelSpace Y] {A : Set W} (hA : Carried J T A)
    (f : FactorMap J L) (hm : Multiplies L T) {B : Set Y} (hB : MeasurableSet B) :
    Carried J T ((f.toFun ⁻¹' B) ∩ A) := by
  obtain ⟨D,mD,sD,U,hu,k,C,hC,rfl⟩ := hA
  let p := fun w ↦ (f.toFun w,k.toFun w)
  have hp : Measurable p := f.preserves.measurable.prodMk k.preserves.measurable
  have hj : IsJoining L U (J.measure.map p) := by
    have h := (identityFactor J).graph_isJoining.map f k
    rw [Measure.map_map (f.preserves.measurable.prodMap k.preserves.measurable)
      (show Measurable (fun x ↦ (x,(identityFactor J).toFun x)) from
        measurable_id.prodMk (identityFactor J).preserves.measurable)] at h
    exact h
  let F : FactorMap J hj.system := by
    refine ⟨p,⟨hp,rfl⟩,?_⟩
    intro g
    funext w
    exact Prod.ext (congrFun (f.equivariant g) w) (congrFun (k.equivariant g) w)
  exact ⟨Y × D,inferInstance,inferInstance,hj.system,hm D U hu _ hj,F,B ×ˢ C,hB.prod hC,rfl⟩

end Family
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFamilyCylinders -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative

namespace Family
universe u
variable {G Z : Type*} [CommGroup G] [MeasurableSpace Z] {T : Mixing.System G Z}
    {W V Y : Type u} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Y]
    {J : Mixing.System G W} {L : Mixing.System G Y} {R : Mixing.System G V}

open MeasurableSpace
variable {ι : Type u} {Y' : ι → Type u} [mY' : ∀ i, MeasurableSpace (Y' i)]

def cylinders (Y' : ι → Type u) [∀ i, MeasurableSpace (Y' i)] :
    Set (Set (∀ i, Y' i)) :=
  {D | ∃ I : Finset (Set (∀ i, Y' i)),
    (∀ A ∈ I, ∃ (i : ι) (B : Set (Y' i)), MeasurableSet B ∧ Function.eval i ⁻¹' B = A) ∧
      D = ⋂ A ∈ I, A}

theorem cylinders_pi : IsPiSystem (cylinders Y') := by
  classical
  rintro _ ⟨I,hi,rfl⟩ _ ⟨J,hj,rfl⟩ _
  refine ⟨I ∪ J,?_,?_⟩
  · intro A hA
    exact (Finset.mem_union.mp hA).elim (hi A) (hj A)
  · ext x
    simp [or_imp,forall_and]

theorem cylinders_measurable {D : Set (∀ i, Y' i)} (hd : D ∈ cylinders Y') :
    MeasurableSet D := by
  obtain ⟨I,hI,rfl⟩ := hd
  refine I.measurableSet_biInter fun A hA ↦ ?_
  obtain ⟨i,B,hB,rfl⟩ := hI A hA
  exact (measurable_pi_apply i) hB

theorem cylinders_generate : generateFrom (cylinders Y') = MeasurableSpace.pi := by
  classical
  apply le_antisymm (generateFrom_le fun _ ↦ cylinders_measurable)
  rw [pi_eq_generateFrom_projections]
  refine generateFrom_mono ?_
  rintro _ ⟨i,B,hB,rfl⟩
  refine ⟨{Function.eval i ⁻¹' B},?_,by simp⟩
  intro A hA
  exact ⟨i,B,hB,(Finset.mem_singleton.mp hA).symm⟩

theorem cylinders_cover : IsCountablySpanning (cylinders Y') :=
  ⟨fun _ ↦ univ,fun _ ↦ ⟨∅,by simp,by simp⟩,iUnion_const _⟩

variable [Countable ι] [∀ i, StandardBorelSpace (Y' i)] {U : ∀ i, Mixing.System G (Y' i)}
    {μ : Measure (∀ i, Y' i)}

theorem carried_cylinder (hm : ∀ i, Multiplies (U i) T) (h : IsFamilyJoining U μ)
    {D : Set (∀ i, Y' i)} (hd : D ∈ cylinders Y') : Carried h.system T D := by
  classical
  obtain ⟨I,hi,rfl⟩ := hd
  induction I using Finset.induction_on with
  | empty =>
    simpa using (carried_univ (J := h.system) (T := T))
  | @insert A I _ ih =>
    rw [Finset.set_biInter_insert]
    obtain ⟨i,B,hB,rfl⟩ := hi A (Finset.mem_insert_self _ _)
    exact carried_inter (ih (fun D hD ↦ hi D (Finset.mem_insert_of_mem hD)))
      (h.coordinateFactor i) (hm i) hB

theorem disjoint_family (hm : ∀ i, Multiplies (U i) T)
    (h : IsFamilyJoining U μ) : Mixing.Disjoint h.system T := by
  intro q hq
  let := hq.probability
  refine ext_of_generate_finite _
    (generateFrom_eq_prod cylinders_generate generateFrom_measurableSet
      cylinders_cover isCountablySpanning_measurableSet).symm
    (cylinders_pi.prod isPiSystem_measurableSet) ?_ (by rw [measure_univ,measure_univ])
  rintro _ ⟨D,hD,E,hE,rfl⟩
  obtain ⟨V,mV,sV,R,hd,F,B,hB,rfl⟩ := carried_cylinder hm h hD
  have he := hd _ (hq.map F (identityFactor T))
  have hh := congrArg (fun ν : Measure (V × Z) ↦ ν (B ×ˢ E)) he
  simp only [Measure.map_apply (F.preserves.measurable.prodMap (identityFactor T).preserves.measurable)
    (hB.prod hE),Measure.prod_prod] at hh
  rw [Measure.prod_prod,F.preserves.measure_preimage hB.nullMeasurableSet]
  exact hh

theorem disjoint_factor [StandardBorelSpace V] (hm : ∀ i, Multiplies (U i) T)
    (h : IsFamilyJoining U μ) (F : FactorMap h.system R) : Mixing.Disjoint R T := by
  have : Nonempty (∀ i, Y' i) := ⟨(Eventually.of_forall
    (f := ae h.system.measure) (fun _ ↦ True.intro)).exists.choose⟩
  intro q hq
  obtain ⟨r,hr,he⟩ := F.exists_joining_lift hq
  rw [← he,disjoint_family hm h _ hr]
  exact (F.preserves.prod (MeasurePreserving.id T.measure)).map_eq

end Family
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearRectangles -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {W : Type*} [MeasurableSpace W]
    {σ : ℕ → Measure (W × W)} {q : Measure (W × W)}

def RectangleConvergence (σ : ℕ → Measure (W × W)) (q : Measure (W × W)) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B →
    Tendsto (fun j ↦ (σ j).real (A ×ˢ B)) atTop (𝓝 (q.real (A ×ˢ B)))

theorem RectangleConvergence.finite [∀ j, IsFiniteMeasure (σ j)] [IsFiniteMeasure q]
    (h : RectangleConvergence σ q) {ι : Type*} (I : Finset ι) (A B : ι → Set W)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) :
    Tendsto (fun j ↦ (σ j).real (⋃ i ∈ I, A i ×ˢ B i)) atTop
      (𝓝 (q.real (⋃ i ∈ I, A i ×ˢ B i))) := by
  classical
  induction I using Finset.induction_on generalizing A B with
  | empty => simp
  | @insert i I _ ih =>
    let F := A i ×ˢ B i
    let D := ⋃ k ∈ I, A k ×ˢ B k
    have hI : Tendsto (fun j ↦ (σ j).real (F ∩ D)) atTop (𝓝 (q.real (F ∩ D))) := by
      have he : F ∩ D = ⋃ k ∈ I, (A i ∩ A k) ×ˢ (B i ∩ B k) := by
        simp only [D,F,inter_iUnion,prod_inter_prod]
      rw [he]
      exact ih _ _ (fun k ↦ (hA i).inter (hA k)) (fun k ↦ (hB i).inter (hB k))
    have he (m : Measure (W × W)) [IsFiniteMeasure m] :
        m.real (⋃ k ∈ insert i I, A k ×ˢ B k) = m.real F + m.real D - m.real (F ∩ D) := by
      rw [Finset.set_biUnion_insert]
      exact eq_sub_of_add_eq (measureReal_union_add_inter' ((hA i).prod (hB i)) (measure_ne_top _ _) (measure_ne_top _ _))
    simp_rw [he]
    exact ((h _ _ (hA i) (hB i)).add (ih A B hA hB)).sub hI

open Metric

theorem RectangleConvergence.balls [∀ j, IsFiniteMeasure (σ j)] [IsFiniteMeasure q]
    [MetricSpace W] [BorelSpace W]
    (h : RectangleConvergence σ q) (I : Finset (W × W)) (r : ℝ) :
    Tendsto (fun j ↦ (σ j).real (⋃ x ∈ I, ball x r)) atTop
      (𝓝 (q.real (⋃ x ∈ I, ball x r))) := by
  simpa only [ball_prod_same,Prod.mk.eta] using
    h.finite I (fun x ↦ ball x.1 r) (fun x ↦ ball x.2 r)
      (fun _ ↦ measurableSet_ball) (fun _ ↦ measurableSet_ball)

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearCompact -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

open Metric
variable {W : Type*} [MeasurableSpace W] [MetricSpace W] [BorelSpace W]
    [SecondCountableTopology W]
    {σ τ : ℕ → Measure (W × W)} {μ ν : Measure (W × W)}
    [∀ j, IsFiniteMeasure (σ j)] [∀ j, IsFiniteMeasure (τ j)]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem compact_bound_of_shear (hσ : RectangleConvergence σ μ)
    (hτ : RectangleConvergence τ ν) {G : Set (W × W)} (hG : IsOpen G)
    {b : ℕ → ℝ} {c : ℝ} (hb : Tendsto b atTop (𝓝 c))
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ A B : Set (W × W),
      MeasurableSet A → MeasurableSet B → A ⊆ G → B ⊆ G → thickening δ A ⊆ B →
      (σ j).real A ≤ (τ j).real B + b j)
    (K : Set (W × W)) (hkg : K ⊆ G) (hk : IsCompact K)
    (U : Set (W × W)) (hu : IsOpen U) (hku : K ⊆ U) :
    μ.real K ≤ ν.real U + c := by
  classical
  obtain ⟨r,hr,hr'⟩ := hk.exists_thickening_subset_open (hG.inter hu) (subset_inter hkg hku)
  obtain ⟨E,hE,hEf,hEc⟩ := hk.finite_cover_balls (half_pos hr)
  let I := hEf.toFinset
  let V := fun t : ℝ ↦ ⋃ x ∈ I, ball x t
  have hm : ∀ t, MeasurableSet (V t) := fun t ↦
    (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet
  have hVE : V r ⊆ G ∩ U := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    exact hr' (mem_thickening_iff.mpr ⟨x,hE (hEf.mem_toFinset.mp hx),hy⟩)
  have hVg : V (r/2) ⊆ G := by
    intro y hy
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    exact (hVE (mem_iUnion₂.mpr ⟨x,hx,ball_subset_ball (half_le_self hr.le) hy⟩)).1
  have hVt : thickening (r/2) (V (r/2)) ⊆ V r := by
    intro y hy
    obtain ⟨z,hz,hyz⟩ := mem_thickening_iff.mp hy
    obtain ⟨x,hx,hzx⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨x,hx,?_⟩
    rw [mem_ball] at hzx ⊢
    linarith [dist_triangle y z x]
  have hkV : K ⊆ V (r/2) := by simpa only [V,I,hEf.mem_toFinset] using hEc
  have hab : μ.real (V (r/2)) ≤ ν.real (V r) + c := by
    refine le_of_tendsto_of_tendsto (hσ.balls I (r/2)) ((hτ.balls I r).add hb) ?_
    filter_upwards [hs _ (half_pos hr)] with j hj
    exact hj _ _ (hm _) (hm _) hVg (hVE.trans inter_subset_left) hVt
  exact (measureReal_mono hkV (measure_ne_top _ _)).trans
    (hab.trans (add_le_add_left (measureReal_mono (hVE.trans inter_subset_right)
      (measure_ne_top _ _)) _))

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearRoof -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

def roof (x : T) := 1 / 2 + rep x
def rot (a : ℝ) (x : T) := x + (a : T)

theorem roof_bounds (x : T) : 1/2 ≤ roof x ∧ roof x < 3/2 := by
  obtain ⟨h,h'⟩ := rep_mem x
  unfold roof
  constructor <;> linarith

theorem roof_measurable : Measurable roof := measurable_const.add rep_measurable

theorem rot_iterate (x : T) (i : ℕ) : (rot a)^[i] x = x + i • (a : T) :=
  translate_iterate _ _ _

theorem roof_deviation (r : Approx a) (x : T) :
    |totalRoof (rot a) roof r.q x - r.q| ≤ (5 : ℝ)/2 := by
  have h : totalRoof (rot a) roof r.q x - r.q =
      (∑ i ∈ Finset.range r.q, phase (rep x) a i) - (r.q : ℝ) / 2 := by
    simp only [totalRoof,roof,rot_iterate,rep_add,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  rw [h]
  exact r.sawtooth (rep x)

scoped instance circleProbability : IsProbabilityMeasure (volume : Measure T) :=
  ⟨UnitAddCircle.measure_univ⟩

theorem circle_infinite (ha : Irrational a) : Infinite T := by
  by_contra! h
  have : Finite T := h
  exact (addOrderOf_pos (a : T)).ne' (infinite_order_iff.mpr ha)

theorem full [StandardBorelSpace X] (S : Suspension R volume (rot a) roof)
    (ha : Irrational a) {t : ℝ} (ht : t ≠ 0) :
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) := by
  obtain ⟨r,hr⟩ := good_returns ha
  have hb : BoundedDeviation volume (rot a) roof (fun j ↦ (r j).q) 1 := by
    refine ⟨5/2,fun j ↦ Eventually.of_forall fun x ↦ ?_⟩
    rw [mul_one]
    exact roof_deviation (r j) x
  let := circle_infinite ha
  obtain ⟨_,_,hf,_⟩ := proposition5_12 S (rot_ergodic ha) hr (return_tendsto r hr) hb ht
  exact hf

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearPlane -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

abbrev Plane := ℝ × ℝ

def region : Set Plane :=
  {w | 0 < w.1 ∧ w.1 < 1 ∧ 0 < w.2 ∧ w.2 < 1 / 2 + w.1}

theorem region_open : IsOpen region :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_const.add continuous_fst))))

variable (S : Suspension R volume (rot a) roof)

def plane (z : X) : Plane := (rep (S.chart z).1, (S.chart z).2)

theorem plane_measurable : Measurable (plane S) :=
  (rep_measurable.comp S.embedding.measurable.fst).prodMk S.embedding.measurable.snd

theorem plane_injective : Function.Injective (plane S) := by
  intro x y h
  apply S.embedding.injective
  have hx := congrArg (fun w : Plane ↦ (w.1 : T)) h
  exact Prod.ext (by simpa only [plane,coe_rep] using hx) (congrArg (fun w : Plane ↦ w.2) h)

theorem plane_embedding [StandardBorelSpace X] : MeasurableEmbedding (plane S) :=
  (plane_measurable S).measurableEmbedding (plane_injective S)

def lift (w : Plane) := run R w.2 (S.base (w.1 : T))

theorem lift_plane (z : X) : lift S (plane S z) = z := by
  simp only [lift,plane,coe_rep,chart_inverse]

theorem plane_lift {w : Plane} (hw : w ∈ region) : plane S (lift S w) = w := by
  have hr : rep (w.1 : T) = w.1 := rep_of_mem ⟨hw.1.le,hw.2.1⟩
  have h : w.2 ∈ Ico 0 (roof (w.1 : T)) := ⟨hw.2.2.1.le,by rw [roof,hr]; exact hw.2.2.2⟩
  simp only [plane,lift,S.rise _ _ h,hr]

/-- Normalized suspension area for the linear roof. Removing the floor
and the vertical cut leaves an open domain with the same area measure. -/
def AreaLaw : Prop := R.measure.map (plane S) = volume.restrict region

def plot (t : ℝ) (z : X) : Plane × Plane := (plane S z,plane S (run R t z))

theorem plot_measurable (t : ℝ) : Measurable (plot S t) :=
  (plane_measurable S).prodMk ((plane_measurable S).comp (run_preserves R t).measurable)

def graph (t : ℝ) : Measure (Plane × Plane) := R.measure.map (plot S t)

instance graph_probability (t : ℝ) : IsProbabilityMeasure (graph S t) :=
  (Measure.isProbabilityMeasure_map_iff (plot_measurable S t).aemeasurable).mpr inferInstance

def input (t : ℝ) (A : Set (Plane × Plane)) := plane S '' (plot S t ⁻¹' A)

variable [StandardBorelSpace X]

theorem input_measurable (t : ℝ) {A : Set (Plane × Plane)} (hA : MeasurableSet A) :
    MeasurableSet (input S t A) :=
  (plane_embedding S).measurableSet_image' ((plot_measurable S t) hA)

theorem input_area (h : AreaLaw S) (t : ℝ) {A : Set (Plane × Plane)} (hA : MeasurableSet A)
    (ha : A ⊆ region ×ˢ region) : volume (input S t A) = graph S t A := by
  have hs : input S t A ⊆ region := by
    rintro _ ⟨z,hz,rfl⟩
    exact (ha hz).1
  rw [← Set.inter_eq_self_of_subset_left hs,← Measure.restrict_apply (input_measurable S t hA),
    ← show R.measure.map (plane S) = _ from h,(plane_embedding S).map_apply,input,
    Set.preimage_image_eq _ (plane_injective S),graph,Measure.map_apply (plot_measurable S _) hA]

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearCrossings -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

variable (S : Suspension R volume (rot a) roof)

theorem crossing (z : X) (t : ℝ) (ht : 0 ≤ t) :
    ∃ m : ℕ, (S.chart (run R t z)).1 = (rot a)^[m] (S.chart z).1 ∧
      (plane S (run R t z)).2 = (plane S z).2 + t - totalRoof (rot a) roof m (S.chart z).1 := by
  classical
  let x := (S.chart z).1
  let u := (S.chart z).2
  have hex : ∃ k : ℕ, u + t < totalRoof (rot a) roof (k+1) x := by
    obtain ⟨k,hk⟩ := exists_nat_gt (2*(u+t))
    refine ⟨k,?_⟩
    have hh : ∑ _i ∈ Finset.range (k+1), (1 : ℝ) / 2 ≤ totalRoof (rot a) roof (k+1) x :=
      Finset.sum_le_sum fun i _ ↦ (roof_bounds _).1
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hh
    linarith
  let n := Nat.find hex
  have hlo : totalRoof (rot a) roof n x ≤ u+t := by
    by_cases hn : n = 0
    · rw [hn]
      have hu : 0 ≤ u := (S.coords z).1
      simpa [totalRoof] using add_nonneg hu ht
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hk]
      exact le_of_not_gt (Nat.find_min hex (show k < n by omega))
  let v := u + t - totalRoof (rot a) roof n x
  have hv : v ∈ Ico 0 (roof ((rot a)^[n] x)) := by
    have hh : u + t < totalRoof (rot a) roof n x + roof ((rot a)^[n] x) := by
      rw [← show totalRoof (rot a) roof (n+1) x =
          totalRoof (rot a) roof n x + roof ((rot a)^[n] x) from Finset.sum_range_succ _ _]
      exact Nat.find_spec hex
    exact ⟨sub_nonneg.mpr hlo,sub_lt_iff_lt_add'.mpr hh⟩
  have hm : S.chart (run R t z) = ((rot a)^[n] x,v) := by
    rw [← S.rise _ _ hv,← S.successive_crossings,← run_add,
      show v + totalRoof (rot a) roof n x = u + t from sub_add_cancel _ _,
      add_comm,run_add]
    exact congrArg (fun w ↦ S.chart (run R t w)) (S.chart_inverse z).symm
  exact ⟨n,congrArg Prod.fst hm,congrArg Prod.snd hm⟩

theorem coord_height (z : X) : (plane S z).2 ∈ Ico 0 (3/2 : ℝ) :=
  ⟨(S.coords z).1,lt_trans (S.coords z).2 (roof_bounds _).2⟩

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearUniform -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

theorem coarse_roof (x : T) (m : ℕ) :
    (m : ℝ) / 2 ≤ totalRoof (rot a) roof m x ∧
      totalRoof (rot a) roof m x ≤ 3 * (m : ℝ) / 2 := by
  have h1 : ∑ _i ∈ Finset.range m, (1 : ℝ) / 2 ≤ totalRoof (rot a) roof m x :=
    Finset.sum_le_sum fun i _ ↦ (roof_bounds _).1
  have h2 : totalRoof (rot a) roof m x ≤ ∑ _i ∈ Finset.range m, (3 : ℝ) / 2 :=
    Finset.sum_le_sum fun i _ ↦ (roof_bounds _).2.le
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h1 h2
  constructor <;> linarith

theorem uniform_roof (r : Approx a) (x : T) (m : ℕ) :
    |totalRoof (rot a) roof m x - m| ≤ (5/2 : ℝ) * m / r.q + r.q := by
  have hp : 0 < (r.q : ℝ) := r.pos'
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases h : m < r.q
    · have hl : (m : ℝ) < r.q := by exact_mod_cast h
      have hq : 0 ≤ (5/2 : ℝ) * m / r.q := by positivity
      obtain ⟨h1,h2⟩ := coarse_roof (a := a) x m
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have hp' : 0 < r.q := by exact_mod_cast hp
      have he : totalRoof (rot a) roof m x =
          totalRoof (rot a) roof k x + totalRoof (rot a) roof r.q ((rot a)^[k] x) := by
        rw [hk,add_comm]
        simp only [totalRoof,Finset.sum_range_add,Function.iterate_add_apply]
        apply congrArg (_ + ·)
        apply Finset.sum_congr rfl
        intro i _
        rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
      have hq := abs_le.mp (roof_deviation r ((rot a)^[k] x))
      have h' := abs_le.mp (ih k (by omega) x)
      rw [he,hk,Nat.cast_add,mul_add,add_div]
      have hc : (5/2 : ℝ) * r.q / r.q = 5/2 := mul_div_cancel_right₀ _ hp.ne'
      rw [hc,abs_le]
      constructor <;> linarith

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearResidual -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

theorem count_bound {x : T} {u v n s : ℝ} {m : ℕ}
    (hs : |s| ≤ 1) (hu : u ∈ Ico 0 (3/2 : ℝ)) (hv : v ∈ Ico 0 (3/2 : ℝ))
    (he : v = u + (n-s) - totalRoof (rot a) roof m x) :
    (m : ℝ) ≤ 2*n+6 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  linarith [hu.2,hv.1,(coarse_roof (a := a) x m).1]

theorem residual_bound (r : Approx a) {x : T} {u v n s : ℝ} {m : ℕ} (hn : 1 ≤ n)
    (hs : |s| ≤ 1) (hu : u ∈ Ico 0 (3/2 : ℝ)) (hv : v ∈ Ico 0 (3/2 : ℝ))
    (he : v = u + (n-s) - totalRoof (rot a) roof m x) :
    |s - m * (s/n)| ≤ 20 / (r.q : ℝ) + (r.q + 3) / n := by
  have hn' : 0 < n := by linarith
  have hp : 0 < (r.q : ℝ) := r.pos'
  have hm : (m : ℝ) ≤ 8 * n := by linarith [count_bound hs hu hv he]
  have hd : |totalRoof (rot a) roof m x - m| ≤ 20 / (r.q : ℝ) * n + r.q := by
    refine (uniform_roof r x m).trans (add_le_add_left ?_ _)
    rw [div_mul_eq_mul_div (20:ℝ) (r.q : ℝ) n]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith
  rw [show s - m * (s/n) = (n-m)*s / n by field_simp,abs_div,abs_mul,
    abs_of_pos hn',div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  refine (mul_le_of_le_one_right (abs_nonneg _) hs).trans ?_
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  obtain ⟨h3,h4⟩ := abs_le.mp hd
  rw [abs_le]
  constructor <;> linarith [hu.1,hv.1,hu.2,hv.2]

theorem small_residual (ha : Irrational a) {s δ : ℝ} (hs : |s| ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℝ in atTop, |s/n| < δ ∧
      ∀ (x : T) (u v : ℝ) (m : ℕ), u ∈ Ico 0 (3/2 : ℝ) → v ∈ Ico 0 (3/2 : ℝ) →
      v = u + (n-s) - totalRoof (rot a) roof m x → |s - m * (s/n)| < δ := by
  obtain ⟨r,hr⟩ := good_returns ha
  have hd : Tendsto (fun j ↦ 20 / ((r j).q : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr)
  obtain ⟨j,hj⟩ := (hd.eventually (gt_mem_nhds (half_pos hδ))).exists
  have hn : Tendsto (fun n : ℝ ↦ ((r j).q + 3) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu : Tendsto (fun n : ℝ ↦ |s/n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using
      (show Tendsto (fun n : ℝ ↦ s/n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id).abs
  filter_upwards [eventually_ge_atTop 1,hn.eventually (gt_mem_nhds (half_pos hδ)),
      hu.eventually (gt_mem_nhds hδ)] with n hn' hn'' hu'
  refine ⟨hu',fun x u v m h1 h2 he ↦ ?_⟩
  refine lt_of_le_of_lt (residual_bound (r j) hn' hs h1 h2 he) ?_
  linarith

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearCut -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

def cut (h : ℝ) : Set T := {y | rep y + h ∉ Ico 0 1}

theorem cut_measurable (h : ℝ) : MeasurableSet (cut h) :=
  measurableSet_Ico.compl.preimage (rep_measurable.add measurable_const)

theorem cut_bound (h : ℝ) : volume (cut h) ≤ ENNReal.ofReal |h| := by
  let D := {u : ℝ | u + h ∉ Ico 0 1}
  have hm : MeasurableSet D := measurableSet_Ico.compl.preimage
    (measurable_id.add measurable_const)
  change volume (rep ⁻¹' D) ≤ _
  rw [← Measure.map_apply rep_measurable hm,rep_preserves.map_eq,Measure.restrict_apply hm]
  by_cases hh : 0 ≤ h
  · have hs : D ∩ Ico 0 1 ⊆ Ico (1-h) 1 := by
      rintro x ⟨hx,h0,h1⟩
      refine ⟨?_,h1⟩
      by_contra! h'
      exact hx ⟨by linarith,by linarith⟩
    refine (measure_mono hs).trans ?_
    rw [Real.volume_Ico,abs_of_nonneg hh,sub_sub_cancel]
  · have hs : D ∩ Ico 0 1 ⊆ Ico 0 (-h) := by
      rintro x ⟨hx,h0,h1⟩
      refine ⟨h0,?_⟩
      by_contra! h'
      exact hx ⟨by linarith,by linarith⟩
    refine (measure_mono hs).trans ?_
    rw [Real.volume_Ico,sub_zero,abs_of_neg (not_le.mp hh)]

def badBase (a h : ℝ) (i : ℕ) : Set ℝ :=
  {x : ℝ | (rot a)^[i] (x : T) ∈ cut h} ∩ Ico 0 1

theorem badBase_bound (a h : ℝ) (i : ℕ) : volume (badBase a h i) ≤ ENNReal.ofReal |h| := by
  have hm : MeasurePreserving (fun x : ℝ ↦ (rot a)^[i] (x : T))
      (volume.restrict (Ico 0 1)) volume :=
    ((rot_preserving (a : T)).iterate i).comp coe_preserves
  change volume (((fun x : ℝ ↦ (rot a)^[i] (x : T)) ⁻¹' cut h) ∩ Ico 0 1) ≤ _
  rw [← Measure.restrict_apply (hm.measurable (cut_measurable h)),
      ← Measure.map_apply hm.measurable (cut_measurable h),hm.map_eq]
  exact cut_bound h

def bad (a h : ℝ) (N : ℕ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ Finset.range N, badBase a h i ×ˢ Ico 0 (3/2 : ℝ)

theorem bad_bound (a h : ℝ) (N : ℕ) :
    volume (bad a h N) ≤ ENNReal.ofReal ((N : ℝ) * |h| * (3/2)) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hh : ∀ i, volume (badBase a h i ×ˢ Ico 0 (3/2 : ℝ)) ≤
      ENNReal.ofReal (|h| * (3/2)) := by
    intro i
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,sub_zero,
      ENNReal.ofReal_mul (abs_nonneg h)]
    exact mul_le_mul_left (badBase_bound _ _ _) _
  refine (Finset.sum_le_sum (fun i _ ↦ hh i)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearShift -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

theorem shifted_rep {x : T} {h : ℝ} (hx : x ∉ cut h) :
    rep (x + (h : T)) = rep x + h := by
  have hm : rep x + h ∈ Ico 0 1 := by
    by_contra hn
    exact hx hn
  simpa only [AddCircle.coe_add,coe_rep] using rep_of_mem hm

theorem shifted_rot {x : T} {h : ℝ} (i : ℕ) :
    (rot a)^[i] (x + (h : T)) = (rot a)^[i] x + (h : T) := by
  rw [rot_iterate,rot_iterate,add_right_comm]

theorem shifted_roof {x : T} {h : ℝ} {m : ℕ}
    (hc : ∀ i ≤ m, (rot a)^[i] x ∉ cut h) :
    totalRoof (rot a) roof m (x + (h : T)) = totalRoof (rot a) roof m x + (m : ℝ)*h := by
  have hs (i) (hi : i ∈ Finset.range m) :
      roof ((rot a)^[i] (x + (h : T))) = roof ((rot a)^[i] x) + h := by
    rw [shifted_rot,roof,roof,shifted_rep (hc i (Finset.mem_range.mp hi).le),add_assoc]
  rw [totalRoof,Finset.sum_congr rfl hs,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,totalRoof]

variable (S : Suspension R volume (rot a) roof)

/-- Exact shear formula before testing whether the translated coordinates
remain inside the suspension area. -/
theorem shift_formula {z : X} {s n h : ℝ} {m : ℕ}
    (hx : (S.chart (run R (n-s) z)).1 = (rot a)^[m] (S.chart z).1)
    (hv : (plane S (run R (n-s) z)).2 =
      (plane S z).2 + (n-s) - totalRoof (rot a) roof m (S.chart z).1)
    (hc : ∀ i ≤ m, (rot a)^[i] (S.chart z).1 ∉ cut h) :
    run R n (lift S (plane S z + (h,0))) =
      lift S (plane S (run R (n-s) z) + (h,s-m*h)) := by
  have he (w : X) (r : ℝ) :
      lift S (plane S w + (h,r)) =
        run R ((plane S w).2 + r) (S.base ((S.chart w).1 + (h : T))) := by
    simp only [lift,plane,Prod.fst_add,Prod.snd_add,AddCircle.coe_add,coe_rep]
  rw [he,he,hx,← shifted_rot,hv,← S.successive_crossings,← run_add,← run_add,
    shifted_roof hc]
  congr 1
  ring

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearGood -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

open Metric
variable (S : Suspension R volume (rot a) roof)

theorem good_shift (ha : Irrational a) {s δ : ℝ} (hs : |s| ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Set (Plane × Plane),
      A ⊆ region ×ˢ region → B ⊆ region ×ˢ region → thickening δ A ⊆ B →
      input S (n-s) A ⊆
        ((fun w ↦ w + (s/(n:ℝ),0)) ⁻¹' input S n B) ∪ bad a (s/n) (2*n+7) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hn.eventually (small_residual ha hs hδ)] with n hn1 hp
  intro A B _hA hB ht
  rintro _ ⟨z,hz,rfl⟩
  by_cases hb : plane S z ∈ bad a (s/n) (2*n+7)
  · exact .inr hb
  left
  let h := s / (n : ℝ)
  have ht' : 0 ≤ (n : ℝ) - s := by linarith [(abs_le.mp hs).2]
  obtain ⟨m,hx,hv⟩ := crossing S z (n-s) ht'
  have hm : m < 2*n+7 := by
    have hk := count_bound hs (coord_height S z) (coord_height S _) hv
    have h' : m ≤ 2*n+6 := by exact_mod_cast hk
    omega
  have hc : ∀ i ≤ m, (rot a)^[i] (S.chart z).1 ∉ cut h := by
    intro i hi hi'
    apply hb
    refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),?_,coord_height S z⟩
    refine ⟨?_,rep_mem _⟩
    change (rot a)^[i] (rep (S.chart z).1 : T) ∈ cut h
    rw [coe_rep]
    exact hi'
  let d := (s - m*h)
  let p := plane S z + (h,0)
  let q := plane S (run R (n-s) z) + (h,d)
  have hq : (p,q) ∈ B := by
    refine ht (mem_thickening_iff.mpr ⟨plot S (n-s) z,hz,?_⟩)
    have hh : |h| < δ := hp.1
    have hd : |d| < δ := hp.2 _ _ _ _ (coord_height S z) (coord_height S _) hv
    change dist (plot S (n-s) z + ((h,0),(h,d))) (plot S (n-s) z) < δ
    rw [dist_eq_norm,add_sub_cancel_left]
    simp only [Prod.norm_def,Real.norm_eq_abs,abs_zero,max_lt_iff]
    exact ⟨⟨hh,hδ⟩,hh,hd⟩
  have hz' : plane S (lift S p) = p := plane_lift S (hB hq).1
  refine ⟨lift S p,?_,hz'⟩
  change (plane S (lift S p),plane S (run R n (lift S p))) ∈ B
  rw [hz',show run R n (lift S p) = lift S q from shift_formula S hx hv hc,
    plane_lift S (hB hq).2]
  exact hq

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearCost -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

open Metric

def cost (s : ℝ) (n : ℕ) := ((2*n+7 : ℕ) : ℝ) * |s / n| * (3/2)

theorem cost_limit (s : ℝ) : Tendsto (cost s) atTop (𝓝 (3 * |s|)) := by
  have hn : Tendsto (fun n : ℕ ↦ 7 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := (((hn.const_add 2).mul_const |s|).mul_const (3/2))
  rw [show (2 + (0:ℝ)) * |s| * (3/2) = 3 * |s| by ring] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn'
  have hn'' : (n : ℝ) ≠ 0 := by positivity
  simp only [cost,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  push_cast
  field_simp

variable [StandardBorelSpace X] (S : Suspension R volume (rot a) roof)

theorem graph_bound (hl : AreaLaw S) (ha : Irrational a) {s δ : ℝ}
    (hs : |s| ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A B : Set (Plane × Plane),
      MeasurableSet A → MeasurableSet B →
      A ⊆ region ×ˢ region → B ⊆ region ×ˢ region → thickening δ A ⊆ B →
      (graph S (n-s)).real A ≤ (graph S n).real B + cost s n := by
  filter_upwards [good_shift S ha hs hδ] with n hn
  intro A B hA hB hAg hBg hAB
  have h := hn A B hAg hBg hAB
  have ht : MeasurePreserving (fun w : Plane ↦ w + (s / (n : ℝ),0)) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) (s/(n:ℝ))).prod
      (measurePreserving_add_right (volume : Measure ℝ) 0)
  have he : graph S (n-s) A ≤ graph S n B + ENNReal.ofReal (cost s n) := by
    rw [← input_area S hl _ hA hAg,← input_area S hl _ hB hBg]
    refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
    rw [ht.measure_preimage (input_measurable S n hB).nullMeasurableSet]
    exact add_le_add le_rfl (bad_bound _ _ _)
  have hc : 0 ≤ cost s n := by unfold cost; positivity
  have h' := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc] at h'
  exact h'

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearGraphs -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

variable (S : Suspension R volume (rot a) roof)

def moved (q : Measure (X × X)) (s : ℝ) : Measure (X × X) :=
  q.map (Prod.map id (run R s))

def plotted (q : Measure (X × X)) (s : ℝ) : Measure (Plane × Plane) :=
  (moved (R := R) q s).map (Prod.map (plane S) (plane S))

theorem moved_measurable (s : ℝ) : Measurable (Prod.map (id : X → X) (run R s)) :=
  measurable_id.prodMap (run_preserves R s).measurable

instance moved_probability (q : Measure (X × X)) [IsProbabilityMeasure q] (s : ℝ) :
    IsProbabilityMeasure (moved (R := R) q s) :=
  (Measure.isProbabilityMeasure_map_iff (moved_measurable (R := R) s).aemeasurable).mpr
    inferInstance

instance plotted_probability (q : Measure (X × X)) [IsProbabilityMeasure q] (s : ℝ) :
    IsProbabilityMeasure (plotted S q s) :=
  (Measure.isProbabilityMeasure_map_iff
    ((plane_measurable S).prodMap (plane_measurable S)).aemeasurable).mpr inferInstance

def Returns (R : Mixing.System (Multiplicative ℝ) X) (n : ℕ → ℕ) (q : Measure (X × X)) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun j ↦ R.measure (A ∩ run R (n j : ℝ) ⁻¹' B)) atTop (𝓝 (q (A ×ˢ B)))

variable {q : Measure (X × X)} {n : ℕ → ℕ}

theorem of_positive_limit (hq : PositiveLimit (timeMap R 1) q) :
    ∃ n, Tendsto n atTop atTop ∧ Returns R n q := by
  obtain ⟨k,hk,h⟩ := hq
  refine ⟨fun j ↦ (k j).toNat,?_,?_⟩
  · apply tendsto_atTop.2
    intro b
    filter_upwards [hk.eventually (eventually_ge_atTop (b:ℤ))] with j hj
    exact Int.toNat_le_toNat hj
  · intro A B hA hB
    refine (h A B hA hB).congr' ?_
    filter_upwards [hk.eventually (eventually_ge_atTop 0)] with j hj
    have hcast : ((k j).toNat : ℝ) = (k j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
    change R.measure (A ∩ run R ((k j : ℝ)*1) ⁻¹' B) =
      R.measure (A ∩ run R ((k j).toNat : ℝ) ⁻¹' B)
    rw [hcast,mul_one]

theorem Returns.probability (h : Returns R n q) : IsProbabilityMeasure q := by
  have hh := h univ univ MeasurableSet.univ MeasurableSet.univ
  simp only [preimage_univ,inter_univ,measure_univ,univ_prod_univ] at hh
  exact ⟨tendsto_nhds_unique hh tendsto_const_nhds⟩

theorem Returns.plotted_convergence (h : Returns R n q) (s : ℝ) :
    RectangleConvergence (fun j ↦ graph S (n j + s)) (plotted S q s) := by
  let := h.probability
  intro A B hA hB
  have hp := plane_measurable S
  have hf := (run_preserves R s).measurable
  have hm := (hp.prodMap hp)
  have he : plotted S q s (A ×ˢ B) =
      q ((plane S ⁻¹' A) ×ˢ (run R s ⁻¹' (plane S ⁻¹' B))) := by
    rw [plotted,Measure.map_apply hm (hA.prod hB),moved,
      Measure.map_apply (moved_measurable s) (hm (hA.prod hB))]
    rfl
  rw [measureReal_def,he]
  have hc := (ENNReal.tendsto_toReal (measure_ne_top q _)).comp
    (h _ _ (hp hA) (hf (hp hB)))
  refine hc.congr' (Eventually.of_forall fun j ↦ ?_)
  simp only [Function.comp_apply]
  rw [measureReal_def,graph,Measure.map_apply (plot_measurable S _) (hA.prod hB)]
  congr 2
  ext z
  simp only [mem_inter_iff,mem_preimage,mem_prod,plot]
  rw [add_comm,run_add]

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearMarginal -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

variable {q : Measure (X × X)} {n : ℕ → ℕ}

theorem Returns.marginals (h : Returns R n q) : q.fst = R.measure ∧ q.snd = R.measure := by
  constructor
  · ext A hA
    rw [Measure.fst_apply hA,← prod_univ]
    have hh := h A _ hA MeasurableSet.univ
    simp only [preimage_univ,inter_univ] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  · ext A hA
    rw [Measure.snd_apply hA,← univ_prod]
    have hh := h _ A MeasurableSet.univ hA
    simp only [univ_inter] at hh
    apply tendsto_nhds_unique hh
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ ?_)
    exact ((run_preserves R _).measure_preimage hA.nullMeasurableSet).symm

variable (S : Suspension R volume (rot a) roof)

theorem Returns.full_region (h : Returns R n q) (hl : AreaLaw S) (s : ℝ) :
    ∀ᵐ x ∂plotted S q s, x ∈ region ×ˢ region := by
  have hm : ∀ᵐ x ∂R.measure, plane S x ∈ region := by
    have hh : ∀ᵐ p ∂R.measure.map (plane S), p ∈ region := by
      rw [show R.measure.map (plane S) = _ from hl]
      exact ae_restrict_mem region_open.measurableSet
    exact ae_of_ae_map (plane_measurable S).aemeasurable hh
  have ha : ∀ᵐ z ∂q, plane S z.1 ∈ region := by
    have h1 : ∀ᵐ x ∂q.fst, plane S x ∈ region := h.marginals.1.symm ▸ hm
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hb : ∀ᵐ z ∂q, plane S (run R s z.2) ∈ region := by
    have h2 : ∀ᵐ x ∂q.snd, plane S (run R s x) ∈ region := by
      rw [h.marginals.2]
      exact (run_preserves R s).quasiMeasurePreserving.ae hm
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  let fp := (plane_measurable S).prodMap (plane_measurable S)
  apply (ae_map_iff fp.aemeasurable
    (region_open.measurableSet.prod region_open.measurableSet)).mpr
  apply (ae_map_iff (moved_measurable s).aemeasurable
    (fp (region_open.measurableSet.prod region_open.measurableSet))).mpr
  exact ha.and hb

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearRegular -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {W : Type*} [MeasurableSpace W] [MetricSpace W] [BorelSpace W]
    {μ ν : Measure W} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegularCompactLTTop] [ν.InnerRegularCompactLTTop]

theorem event_bound_of_compact {G : Set W} (hG : MeasurableSet G)
    (hfull : ∀ᵐ x ∂μ, x ∈ G) {c : ℝ}
    (h : ∀ K ⊆ G, IsCompact K → ∀ U, IsOpen U → K ⊆ U → μ.real K ≤ ν.real U + c)
    (A : Set W) (hA : MeasurableSet A) : μ.real A ≤ ν.real A + c := by
  have he : μ.real A = μ.real (A ∩ G) := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun ha ↦ ⟨ha,hx⟩,fun h ↦ h.1⟩
  rw [he]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨K,hk,hK,hK'⟩ := (hA.inter hG).exists_isCompact_sdiff_lt (measure_ne_top μ _) hd.ne'
  obtain ⟨U,hu,hU,hU'⟩ := hK.exists_isOpen_lt_add (μ := ν) hd.ne'
  have h1 : μ.real (A ∩ G) - μ.real K ≤ ε/2 := by
    rw [← measureReal_sdiff hk hK.measurableSet]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hK'.le).trans
      (ENNReal.toReal_ofReal (half_pos hε).le).le
  have h2 := ENNReal.toReal_mono (by finiteness) hU'.le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (half_pos hε).le] at h2
  change ν.real U ≤ ν.real K + _ at h2
  have h3 := measureReal_mono (μ := ν) (hk.trans inter_subset_left)
  linarith [h K (hk.trans inter_subset_right) hK U hU hu]

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearVariation -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X : Type*} [MeasurableSpace X]

/-- Convert the one-sided set estimate to the norm of test integrals
with the convention in Lemma 5.9. -/
theorem test_bound_of_event {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ A : Set X, MeasurableSet A → μ.real A ≤ ν.real A + c)
    (H : X → ℝ) (hm : Measurable H) (hb : ∀ x, |H x| ≤ 1) :
    |(∫ x, H x ∂μ) - ∫ x, H x ∂ν| ≤ 2 * c := by
  let ρ := ν ⊓ μ
  have hν : ρ ≤ ν := inf_le_left
  have hμ : ρ ≤ μ := inf_le_right
  have hρ : (1 : ℝ≥0∞) - ENNReal.ofReal c ≤ ρ univ := by
    rw [show ρ = ν ⊓ μ from rfl,Measure.inf_apply MeasurableSet.univ]
    apply le_sInf
    rintro _ ⟨A,rfl⟩
    rw [inter_univ,inter_univ,tsub_le_iff_right]
    have hA : μ A ≤ ν A + ENNReal.ofReal c := by
      let B := toMeasurable ν A
      have hB := h B (measurableSet_toMeasurable _ _)
      refine (measure_mono (subset_toMeasurable ν A) (μ := μ)).trans ?_
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
      rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc]
      simpa only [B,measureReal_def,measure_toMeasurable] using hB
    calc
      1 = μ (A ∪ Aᶜ) := by simp
      _ ≤ μ A + μ Aᶜ := measure_union_le _ _
      _ ≤ ν A + ENNReal.ofReal c + μ Aᶜ := add_le_add_left hA _
      _ = ν A + μ Aᶜ + ENNReal.ofReal c := by ac_rfl
  have : IsFiniteMeasure ρ := ⟨lt_of_le_of_lt (hμ _) (measure_lt_top _ _)⟩
  have hj (σ : Measure X) [IsFiniteMeasure σ] : Integrable H σ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa using hb x)
  have hk (σ : Measure X) [IsProbabilityMeasure σ] (hs : ρ ≤ σ) :
      |(∫ x, H x ∂σ) - ∫ x, H x ∂ρ| ≤ c := by
    have : IsFiniteMeasure (σ - ρ) :=
      ⟨lt_of_le_of_lt (Measure.sub_le (ν := ρ) _) (measure_lt_top σ _)⟩
    have hh := norm_integral_le_of_norm_le_const (μ := σ - ρ) (f := H) (C := 1)
      (Eventually.of_forall fun x ↦ by simpa using hb x)
    rw [Real.norm_eq_abs,one_mul,measureReal_def,Measure.sub_apply MeasurableSet.univ hs,
      measure_univ] at hh
    have hl : (1 : ℝ≥0∞) - ρ univ ≤ ENNReal.ofReal c := by
      rw [tsub_le_iff_right,add_comm]
      exact tsub_le_iff_right.mp hρ
    have he := integral_add_measure (hj (σ-ρ)) (hj ρ)
    rw [Measure.sub_add_cancel_of_le hs] at he
    rw [he,add_sub_cancel_right]
    exact hh.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans (ENNReal.toReal_ofReal hc).le)
  rw [two_mul]
  exact (abs_sub_le _ (∫ x, H x ∂ρ) _).trans
    (add_le_add (hk μ hμ) ((abs_sub_comm _ _).le.trans (hk ν hν)))

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShear -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

variable [StandardBorelSpace X] (S : Suspension R volume (rot a) roof)
    {q : Measure (X × X)} {n : ℕ → ℕ}

theorem shear_area (hl : AreaLaw S) (ha : Irrational a) (hn : Tendsto n atTop atTop)
    (h : Returns R n q) {s : ℝ} (hs : |s| ≤ 1) :
    ∀ A, MeasurableSet A → (plotted S q (-s)).real A ≤ (plotted S q 0).real A + 3*|s| := by
  let := h.probability
  have hp := h.plotted_convergence S (-s)
  have h0 := h.plotted_convergence S 0
  simp only [← sub_eq_add_neg] at hp
  simp only [add_zero] at h0
  apply event_bound_of_compact _ (h.full_region S hl (-s))
  · refine compact_bound_of_shear hp h0 (region_open.prod region_open)
      ((cost_limit s).comp hn) ?_
    exact fun δ hδ ↦ hn.eventually (graph_bound S hl ha hs hδ)
  · exact region_open.measurableSet.prod region_open.measurableSet

theorem shear_event (hl : AreaLaw S) (ha : Irrational a) (hn : Tendsto n atTop atTop)
    (h : Returns R n q) {s : ℝ} (hs : |s| ≤ 1) :
    ∀ A, MeasurableSet A → (moved (R := R) q s).real A ≤ q.real A + 3*|s| := by
  let p := Prod.map (plane S) (plane S)
  have hp : MeasurableEmbedding p := by
    apply ((plane_measurable S).prodMap (plane_measurable S)).measurableEmbedding
    exact (plane_injective S).prodMap (plane_injective S)
  have hz : moved (R := R) q 0 = q := by
    rw [moved,show Prod.map id (run R 0) = (id : X × X → X × X) by
      ext x <;> simp [run_zero],Measure.map_id]
  intro A hA
  have hs' : |-s| ≤ 1 := by simpa using hs
  have hh := shear_area S hl ha hn h hs' _ (hp.measurableSet_image' hA)
  rw [neg_neg,abs_neg,plotted,plotted,hz] at hh
  change ((moved (R := R) q s).map p).real (p '' A) ≤ (q.map p).real (p '' A) + _ at hh
  simpa only [measureReal_def,hp.map_apply,Set.preimage_image_eq _ hp.injective] using hh

/-- Lemma 5.9 in the suspension area coordinates, for every positive
integer-time rectangular graph limit and all bounded measurable tests. -/
theorem lemma5_9 (hl : AreaLaw S) (ha : Irrational a)
    (hq : PositiveLimit (timeMap R 1) q) : ShearBound q (asEquiv R) := by
  obtain ⟨n,hn,h⟩ := of_positive_limit hq
  let := h.probability
  intro s hs H hm hb
  have hh := test_bound_of_event (by positivity) (shear_event S hl ha hn h hs) H hm hb
  rw [moved,integral_map (moved_measurable s).aemeasurable hm.aestronglyMeasurable,
    show (2 : ℝ) * (3 * |s|) = 6 * |s| by ring] at hh
  exact hh

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearContinuity -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

open scoped symmDiff

def ContinuousReturns (R : Mixing.System (Multiplicative ℝ) X) : Prop :=
  ∀ A : Set X, MeasurableSet A →
    Tendsto (fun t ↦ R.measure (A ∩ run R t ⁻¹' Aᶜ)) (𝓝 0) (𝓝 0)

/-- Strong continuity on indicators follows from vertical translation
of the chart, including events meeting a roof crossing. -/
theorem continuous_returns [StandardBorelSpace X]
    (S : Suspension R volume (rot a) roof) (hl : AreaLaw S) : ContinuousReturns R := by
  intro A hA
  let D := plane S '' A
  have hD : MeasurableSet D := (plane_embedding S).measurableSet_image' hA
  have hf : volume D ≠ ∞ := by
    have hs : D ⊆ Ico 0 1 ×ˢ Ico 0 (3/2 : ℝ) := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨Exchange.rep_mem _,coord_height S z⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hs)
    simp [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico]
  let G := fun t : ℝ ↦ (⟨fun w : Plane ↦ w + (0,t),continuous_id.add continuous_const⟩ : C(Plane,Plane))
  have hc : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add (continuous_const.prodMk continuous_fst))
  have hp (t : ℝ) : MeasurePreserving (G t) volume volume :=
    (measurePreserving_add_right (volume : Measure ℝ) 0).prod
      (measurePreserving_add_right (volume : Measure ℝ) t)
  have h0 := tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto 0)
    (Eventually.of_forall hp) (hp 0) hD.nullMeasurableSet hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) ?_
  intro t
  let E := (G t ⁻¹' D) ∆ (G 0 ⁻¹' D)
  have hle : R.measure (plane S ⁻¹' E) ≤ volume E := by
    rw [← (plane_embedding S).map_apply,show R.measure.map (plane S) = _ from hl]
    exact Measure.restrict_le_self _
  refine (measure_mono ?_).trans hle
  rintro x ⟨hx,ht⟩
  refine Or.inr ⟨?_,?_⟩
  · change plane S x + (0,0) ∈ D
    rw [show ((0,0) : Plane) = 0 from rfl,add_zero]
    exact ⟨x,hx,rfl⟩
  · change plane S x + (0,t) ∉ D
    rintro ⟨y,hy,he⟩
    have he' := lift_plane S y
    rw [he] at he'
    simp only [lift,plane,Prod.snd_add,Prod.fst_add,add_zero,Exchange.coe_rep] at he'
    rw [add_comm,run_add,S.chart_inverse] at he'
    exact ht (he'.symm ▸ hy)

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearCore -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

def core (R : Mixing.System (Multiplicative ℝ) X) (A : Set X) :=
  {x | ∀ᵐ t : ℝ ∂volume, run R t x ∈ A}

theorem measurable_core (hR : Joint R) (hA : MeasurableSet A) :
    MeasurableSet (core R A) := by
  let F := {z : X × ℝ | run R z.2 z.1 ∉ A}
  have hm : Measurable (Function.uncurry (run R)) := hR
  have hF : MeasurableSet F := hA.compl.preimage (hm.comp measurable_swap)
  have hh : Measurable (fun x ↦ volume (Prod.mk x ⁻¹' F)) :=
    measurable_measure_prodMk_left hF
  have he : core R A = {x | volume (Prod.mk x ⁻¹' F) = 0} := by
    ext x
    exact ae_iff
  rw [he]
  exact measurableSet_eq_fun hh measurable_const

theorem invariant_core (R : Mixing.System (Multiplicative ℝ) X) (A : Set X) (t : ℝ) (x : X) :
    run R t x ∈ core R A ↔ x ∈ core R A := by
  have h : ∀ s z, z ∈ core R A → run R s z ∈ core R A := by
    intro s z hz
    filter_upwards [(measurePreserving_add_right volume s).quasiMeasurePreserving.ae hz] with u hu
    rw [← run_add]
    exact hu
  refine ⟨fun hx ↦ ?_,h t x⟩
  simpa only [← run_add,neg_add_cancel,run_zero] using h (-t) _ hx

theorem core_full_iff (hR : Joint R) (hA : MeasurableSet A) :
    (∀ᵐ x ∂R.measure, x ∈ core R A) ↔ ∀ᵐ x ∂R.measure, x ∈ A := by
  have hm : Measurable (Function.uncurry (run R)) := hR
  constructor
  · intro h
    have hp : ∀ᵐ z ∂R.measure.prod (volume : Measure ℝ), run R z.2 z.1 ∈ A :=
      (Measure.ae_prod_iff_ae_ae (hA.preimage (hm.comp measurable_swap))).mpr h
    have hs : ∀ᵐ z ∂(volume : Measure ℝ).prod R.measure, run R z.1 z.2 ∈ A :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
    obtain ⟨t,ht⟩ := (Measure.ae_ae_of_ae_prod hs).exists
    filter_upwards [(run_preserves R (-t)).quasiMeasurePreserving.ae ht] with x hx
    change run R t (run R (-t) x) ∈ A at hx
    rwa [← run_add,add_neg_cancel,run_zero] at hx
  · intro h
    have hp : ∀ᵐ z ∂(volume : Measure ℝ).prod R.measure, run R z.1 z.2 ∈ A :=
      (Measure.ae_prod_iff_ae_ae (hA.preimage hm)).mpr
        (Eventually.of_forall fun t ↦ (run_preserves R t).quasiMeasurePreserving.ae h)
    have hs : ∀ᵐ z ∂R.measure.prod (volume : Measure ℝ), run R z.2 z.1 ∈ A :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
    exact Measure.ae_ae_of_ae_prod hs

theorem full_of_core (hR : Joint R) (he : R.IsErgodic) (hA : MeasurableSet A)
    (hp : R.measure (core R A) ≠ 0) : ∀ᵐ x ∂R.measure, x ∈ A := by
  have hi (g : Multiplicative ℝ) : R.act g ⁻¹' core R A =ᵐ[R.measure] core R A :=
    Eventually.of_forall fun x ↦ propext (invariant_core R A g.toAdd x)
  rcases eventuallyEmptyOrUniv_iff.mp (he _ (measurable_core hR hA) hi) with h | h
  · exact (core_full_iff hR hA).mp h
  · exact (hp (by simpa [ae_iff] using h)).elim

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearPeriod -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

def period (R : Mixing.System (Multiplicative ℝ) X) (A : Set X) (s : ℝ) : Prop :=
  ∀ᵐ x ∂R.measure, run R s x ∈ A ↔ x ∈ A

theorem period.add {s t : ℝ} (hs : period R A s) (ht : period R A t) :
    period R A (s+t) := by
  filter_upwards [ht,(run_preserves R t).quasiMeasurePreserving.ae hs] with x hx hy
  rw [run_add]
  exact hy.trans hx

theorem period.neg {s : ℝ} (hs : period R A s) : period R A (-s) := by
  filter_upwards [(run_preserves R (-s)).quasiMeasurePreserving.ae hs] with x hx
  rw [← run_add,add_neg_cancel,run_zero] at hx
  exact hx.symm

theorem period.abs {s : ℝ} (hs : period R A s) : period R A |s| := by
  rcases abs_choice s with h|h
  · rwa [h]
  · rw [h]
    exact hs.neg

theorem period.mul {s : ℝ} (hs : period R A s) (n : ℕ) : period R A ((n : ℝ) * s) := by
  induction n with
  | zero => simp [period,run_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.add hs

theorem all_periods (h : ∀ s, |s| < 1/6 → period R A s) (t : ℝ) : period R A t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (6 * |t|)
  have hp : (0:ℝ) < n := by linarith [abs_nonneg t]
  have ht : |t / n| < 1/6 := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    linarith
  simpa only [mul_div_cancel₀ _ hp.ne'] using (h _ ht).mul n

theorem period.compl {s : ℝ} (hs : period R A s) : period R Aᶜ s := by
  filter_upwards [hs] with x hx
  exact not_congr hx

theorem period_of_overlap (hR : Joint R) (he : R.IsErgodic) (hA : MeasurableSet A)
    (h : (timeMap R 1).LimitCoupling p q) {r : ℝ}
    (hr : ∀ᵐ z ∂q, z.1 ∈ A ↔ run R r z.2 ∈ A)
    {s : ℝ} (hov : ∀ D : Set (X × X), MeasurableSet D → q D = 0 →
      moved (R := R) q s D ≠ 1) : period R A s := by
  let H : IsJoining R R q :=
    ⟨h.joining.probability,h.joining.fst,h.joining.snd,fun g ↦ invariant_flow h g.toAdd⟩
  let := H.probability
  have hJ : Joint H.system := by
    have hm : Measurable (Function.uncurry (run R)) := hR
    exact (hm.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hm.comp (measurable_fst.prodMk measurable_snd.snd))
  let D := {z : X × X | z.1 ∈ A ↔ run R r z.2 ∈ A}
  let E := {x | run R s x ∈ A ↔ x ∈ A}
  have hD : MeasurableSet D := (hA.preimage measurable_fst).iff
    (hA.preimage ((run_preserves R r).measurable.comp measurable_snd))
  have hE : MeasurableSet E := (hA.preimage (run_preserves R s).measurable).iff hA
  let C := core H.system D
  have hm : MeasurableSet C := measurable_core hJ hD
  have hfull : ∀ᵐ z ∂q, z ∈ C := (core_full_iff hJ hD).mpr hr
  refine full_of_core hR he hE ?_
  intro hz
  have hq : ∀ᵐ z ∂q, z.2 ∉ core R E := H.snd.quasiMeasurePreserving.ae
    (show ∀ᵐ x ∂R.measure, x ∉ core R E by simpa [ae_iff] using hz)
  apply hov Cᶜ hm.compl (ae_iff.mp hfull)
  rw [moved,Measure.map_apply (moved_measurable s) hm.compl]
  rw [← measure_univ (μ := q)]
  apply (ae_eq_univ_iff_measure_eq ((moved_measurable s) hm.compl).nullMeasurableSet).mp
  filter_upwards [hfull,hq] with z hc hn
  apply propext
  refine iff_true_intro ?_
  intro hc'
  apply hn
  apply (invariant_core R E r z.2).mp
  change ∀ᵐ t : ℝ ∂volume, run R t z.1 ∈ A ↔ run R r (run R t z.2) ∈ A at hc
  change ∀ᵐ t : ℝ ∂volume, run R t z.1 ∈ A ↔ run R r (run R t (run R s z.2)) ∈ A at hc'
  filter_upwards [hc,hc'] with t ht ht'
  change run R s (run R t (run R r z.2)) ∈ A ↔ run R t (run R r z.2) ∈ A
  rw [← run_add R t r,add_comm t r,run_add,← run_add R s r,add_comm s r,run_add,← run_add R s t,
    add_comm s t,run_add]
  exact ht'.symm.trans ht

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearPeriodic -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

theorem graph_period_implication {u : Ultrafilter ℕ} {t r : ℝ} {n : ℕ → Multiplicative ℤ}
    (hc : ContinuousReturns R) (hA : MeasurableSet A) (ht : period R A t)
    (hn : Tendsto (fun j ↦ r + ((n j).toAdd : ℝ) - (j : ℝ)*t) (u : Filter ℕ) (𝓝 0))
    (h : (timeMap R 1).LimitCoupling (u.map n) q) :
    ∀ᵐ z ∂q, z.1 ∈ A → run R r z.2 ∈ A := by
  have hq := h.limit A (run R r ⁻¹' Aᶜ) hA ((run_preserves R r).measurable hA.compl)
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at hq
  have h0 : q (A ×ˢ (run R r ⁻¹' Aᶜ)) = 0 := by
    apply tendsto_nhds_unique hq
    refine ((hc A hA).comp hn).congr' (Eventually.of_forall fun j ↦ ?_)
    let d := r + ((n j).toAdd : ℝ) - (j : ℝ) * t
    apply measure_congr
    filter_upwards [(run_preserves R d).quasiMeasurePreserving.ae (ht.mul j)] with x hx
    apply propext
    change (x ∈ A ∧ run R d x ∉ A) ↔
      (x ∈ A ∧ run R r (run R (((n j).toAdd : ℝ)*1) x) ∉ A)
    rw [mul_one,← run_add]
    rw [← run_add,show (j : ℝ)*t + d = r + ((n j).toAdd : ℝ) by dsimp [d]; ring] at hx
    exact and_congr_right fun _ ↦ not_congr hx.symm
  rw [ae_iff]
  simp only [not_imp]
  exact h0

theorem graph_period [StandardBorelSpace X] (hc : ContinuousReturns R)
    (hA : MeasurableSet A) {t : ℝ} (ht : period R A t) (ht' : 0 < t) :
    ∃ (p : Ultrafilter (Multiplicative ℤ)) (q : Measure (X × X)) (r : ℝ),
      (timeMap R 1).LimitCoupling p q ∧ PositiveLimit (timeMap R 1) q ∧
        ∀ᵐ z ∂q, z.1 ∈ A ↔ run R r z.2 ∈ A := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let n : ℕ → Multiplicative ℤ := fun j ↦ ofAdd ⌊(j : ℝ) * t⌋
  let d := fun j : ℕ ↦ Int.fract ((j : ℝ)*t)
  have hd : Icc (0:ℝ) 1 ∈ u.map d :=
    (Eventually.of_forall (fun j ↦ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩) :
      ∀ᶠ j in (u : Filter ℕ), d j ∈ Icc (0:ℝ) 1)
  obtain ⟨r,_,hr⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map d) hd
  have hn : Tendsto (fun j ↦ r + ((n j).toAdd : ℝ) - (j : ℝ)*t) (u : Filter ℕ) (𝓝 0) := by
    have ht0 : Tendsto d (u : Filter ℕ) (𝓝 r) := hr
    have h' := (tendsto_const_nhds (x := r)).sub ht0
    rw [sub_self] at h'
    refine h'.congr' (Eventually.of_forall fun j ↦ ?_)
    change r - Int.fract ((j : ℝ)*t) = r + (⌊(j : ℝ)*t⌋ : ℤ) - (j : ℝ)*t
    rw [Int.fract]
    ring
  have hp : (u.map n : Filter (Multiplicative ℤ)) ≤ positiveTimes := by
    rw [Ultrafilter.coe_map]
    exact Tendsto.le_comap (tendsto_map'_iff.mpr
      ((tendsto_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht')).mono_left hu))
  obtain ⟨q,hq⟩ := (timeMap R 1).exists_limitCoupling (u.map n)
  have : positiveTimes.IsCountablyGenerated := by unfold positiveTimes; infer_instance
  obtain ⟨k,hk,hlim⟩ := graph_limit_sequence _ hq positiveTimes hp
  refine ⟨u.map n,q,r,hq,⟨toAdd ∘ k,tendsto_comap.comp hk,hlim⟩,?_⟩
  filter_upwards [graph_period_implication hc hA ht hn hq,
    graph_period_implication hc hA.compl ht.compl hn hq] with z hz hz'
  exact ⟨hz,not_imp_not.mp hz'⟩

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearErgodic -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

variable [StandardBorelSpace X] (S : Suspension R volume (rot a) roof)

/-- A limiting graph cannot carry a nonconstant common indicator.
Its joint translates form a strictly invariant relation, and overlap
under small vertical shifts would force arbitrarily small periods. -/
theorem trivial_common_event (hl : AreaLaw S) (ha : Irrational a)
    (h : (timeMap R 1).LimitCoupling p q) (hq : PositiveLimit (timeMap R 1) q)
    (hA : MeasurableSet A) {r : ℝ} (hr : ∀ᵐ z ∂q, z.1 ∈ A ↔ run R r z.2 ∈ A) :
    EventuallyEmptyOrUniv A (ae R.measure) := by
  have he := S.ergodic (Exchange.rot_ergodic ha)
  have hp : ∀ s, |s| < 1/6 → period R A s := by
    obtain ⟨n,hn,hret⟩ := of_positive_limit hq
    intro s hs
    apply period_of_overlap S.joint he hA h hr
    intro D hD hz h1
    have hb := shear_event S hl ha hn hret (show |s| ≤ 1 by linarith) D hD
    rw [measureReal_def,measureReal_def,hz,h1,ENNReal.toReal_one,ENNReal.toReal_zero] at hb
    linarith
  apply he _ hA
  intro g
  filter_upwards [all_periods hp g.toAdd] with x hx
  exact propext hx

/-- Every nonzero time is ergodic. This conclusion follows from the shear
bound itself without a spectral theorem for special flows. -/
theorem all_ergodic (hl : AreaLaw S) (ha : Irrational a) (t : ℝ) (ht : t ≠ 0) :
    Ergodic (asEquiv R t) R.measure := by
  refine ⟨run_preserves R t,⟨?_⟩⟩
  intro A hA hi
  let D := toMeasurable R.measure A
  have hd : MeasurableSet D := measurableSet_toMeasurable _ _
  have he : D =ᵐ[R.measure] A := hA.toMeasurable_ae_eq
  have hper : period R D t := by
    filter_upwards [hi,he,(run_preserves R t).quasiMeasurePreserving.ae he] with x hx h1 h2
    exact (iff_of_eq h2).trans ((iff_of_eq hx).trans (iff_of_eq h1).symm)
  obtain ⟨p,q,r,h,hq,hr⟩ := graph_period (continuous_returns S hl) hd hper.abs (abs_pos.mpr ht)
  have htr := trivial_common_event S hl ha h hq hd hr
  rw [eventuallyEmptyOrUniv_iff] at htr ⊢
  rcases htr with htr|htr
  · left
    filter_upwards [he,htr] with x hx hx'
    exact (iff_of_eq hx).mp hx'
  · right
    filter_upwards [he,htr] with x hx hx'
    exact fun h ↦ hx' ((iff_of_eq hx).mpr h)

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesShearMild -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

theorem same_indicator {G Y : Type*} [CommGroup G] [MeasurableSpace Y]
    {V : Mixing.System G Y} {u : Ultrafilter G} {η : Measure (Y × Y)}
    (h : V.LimitCoupling u η) (hu : ultrafilterOperator V.koopmanRep u = 1)
    {B : Set Y} (hB : MeasurableSet B) :
    ∀ᵐ z ∂η, z.1 ∈ B ↔ z.2 ∈ B := by
  let := h.joining.probability
  have hn (E : Set Y) (hE : MeasurableSet E) : ∀ᵐ z ∂η, z.1 ∈ E → z.2 ∈ E := by
    have he := h.real_rect hE hE.compl
    rw [V.setIntegral_eventLimit u hE hE.compl,hu] at he
    have hc := koopman_event_coeff V 1 hE hE.compl
    rw [map_one,V.act_one,preimage_id,inter_compl_self,measureReal_empty] at hc
    have he' : η.real (E ×ˢ Eᶜ) = 0 := he.trans (congrArg Complex.re hc)
    have hz : η (E ×ˢ Eᶜ) = 0 := (ENNReal.toReal_eq_zero_iff _).mp he' |>.resolve_right
      (measure_ne_top _ _)
    rw [ae_iff]
    simp only [not_imp]
    exact hz
  filter_upwards [hn B hB,hn Bᶜ hB.compl] with z hz hz'
  exact ⟨hz,not_imp_not.mp hz'⟩

variable [StandardBorelSpace X] (S : Suspension R volume (rot a) roof)

theorem no_rigid_event (hl : AreaLaw S) (ha : Irrational a) {Y : Type*} [MeasurableSpace Y]
    {V : Mixing.System (Multiplicative ℤ) Y} (F : FactorMap (timeMap R 1) V)
    (h : (p : Filter (Multiplicative ℤ)) ≤ positiveTimes)
    (hp : ultrafilterOperator V.koopmanRep p = 1)
    {B : Set Y} (hB : MeasurableSet B) (hb : 0 < V.measure B) (hb' : V.measure B < 1) :
    False := by
  obtain ⟨q,hq⟩ := (timeMap R 1).exists_limitCoupling p
  have : positiveTimes.IsCountablyGenerated := by unfold positiveTimes; infer_instance
  obtain ⟨n,hn,hlim⟩ := graph_limit_sequence _ hq positiveTimes h
  have hf : PositiveLimit (timeMap R 1) q := ⟨toAdd ∘ n,tendsto_comap.comp hn,hlim⟩
  have hh := same_indicator (hq.factor F) hp hB
  have he : ∀ᵐ z ∂q, z.1 ∈ F.toFun ⁻¹' B ↔ run R 0 z.2 ∈ F.toFun ⁻¹' B := by
    filter_upwards [ae_of_ae_map (F.preserves.measurable.prodMap
      F.preserves.measurable).aemeasurable hh] with z hz
    rw [run_zero]
    exact hz
  have hm := F.preserves.measurable hB
  have h' := trivial_common_event S hl ha hq hf hm he
  have hμ : R.measure (F.toFun ⁻¹' B) = V.measure B :=
    F.preserves.measure_preimage hB.nullMeasurableSet
  rcases eventuallyEmptyOrUniv_iff.mp h' with h1 | h0
  · have hu : F.toFun ⁻¹' B =ᵐ[R.measure] univ := by
      filter_upwards [h1] with x hx
      exact propext (iff_true_intro hx)
    rw [← hμ,measure_congr hu,measure_univ] at hb'
    exact lt_irrefl _ hb'
  · have hz : R.measure (F.toFun ⁻¹' B) = 0 := by
      simp only [ae_iff,not_not] at h0
      exact h0
    exact hb.ne' (hμ.symm.trans hz)

theorem mild (hl : AreaLaw S) (ha : Irrational a) :
    IsMildlyMixing (timeMap R 1).koopmanZeroRep := by
  have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  apply (isMildlyMixing_iff_isUMixing_freeIdempotents _).mpr
  intro u hu
  let Z := timeMap R 1
  let T := Z.generatedFactor {u}
  let F := Z.generatedFactorMap {u}
  have hT := T.ultrafilterOperator_eq_one_of_generated_idempotent u hu.2 (lemma8 Z {u})
  by_contra hn
  have hm : ¬ Z.IsUMixing {u} := fun h ↦ hn (h u (mem_singleton u))
  obtain ⟨B,hB,h₀,h₁⟩ := Z.generatedFactor_nontrivial_of_not_isUMixing hm
  rcases time_dichotomy u hu.1 with hp | hp
  · exact no_rigid_event S hl ha F hp hT hB h₀ h₁
  · have hi : ultrafilterOperator T.koopmanRep (inverseUltrafilter u) = 1 := by
      rw [ultrafilterOperator_inverse,hT,ContinuousLinearMap.adjoint_one]
    exact no_rigid_event S hl ha F hp hi hB h₀ h₁

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearMultiplier -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

universe u
variable [StandardBorelSpace X] (S : Suspension R volume (rot a) roof)

/-- The multiplier assertion in Theorem 5.6. -/
theorem multipliers (hl : AreaLaw S) (ha : Irrational a)
    {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    (U : Mixing.System (Multiplicative ℤ) Y)
    {b : ℝ} (hb : 0 < b) (hp : PartialRigiditySequence U b) :
    Family.Multiplies U (timeMap R 1) := by
  intro V mV sV W hd η hj
  have : Nonempty X := ⟨(Eventually.of_forall
    (f := ae R.measure) (fun _ ↦ True.intro)).exists.choose⟩
  have : Nonempty Y := ⟨(Eventually.of_forall
    (f := ae U.measure) (fun _ ↦ True.intro)).exists.choose⟩
  have : Nonempty V := ⟨(Eventually.of_forall
    (f := ae W.measure) (fun _ ↦ True.intro)).exists.choose⟩
  refine proposition5_8 (asEquiv R) (run_add R) ?_ (all_ergodic S hl ha)
    (fun _ h ↦ (lemma5_9 S hl ha h).tv) hb hp hd hj
  intro t g
  funext z
  change run R t (run R _ z) = run R _ (run R t z)
  rw [← run_add,← run_add,add_comm]

def PR {Y : Type u} [MeasurableSpace Y] (U : Mixing.System (Multiplicative ℤ) Y) : Prop :=
  ∃ b, 0 < b ∧ PartialRigiditySequence U b

/-- It is enough to use finite positive combinations of arbitrary
measure-preserving maps, which include the automorphisms in class C. -/
def FiniteLimit {Y : Type u} [MeasurableSpace Y] (U : Mixing.System (Multiplicative ℤ) Y) : Prop :=
  ∃ (k : ℕ) (p : Ultrafilter (Multiplicative ℤ)) (w : Fin k → ℝ) (g : Fin k → Y → Y)
    (h : ∀ i, MeasurePreserving (g i) U.measure U.measure),
    0 < k ∧ p ∈ freeUltrafilters (Multiplicative ℤ) ∧ (∀ i, 0 < w i) ∧
      ∀ f, ultrafilterOperator U.koopmanRep p f =
        ∑ i, w i • Lp.compMeasurePreserving (g i) (h i) f

theorem FiniteLimit.pr {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
    {U : Mixing.System (Multiplicative ℤ) Y} (hu : FiniteLimit U) : PR U := by
  have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  obtain ⟨k,p,w,g,h,hk,hp,hw,he⟩ := hu
  refine ⟨_,?_,(finiteRectangleLimit_of_operator U p w g h he).partialRigiditySequence hp hw h⟩
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (hw i)) Finset.univ_nonempty

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearTheorem -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ} {q : Measure (X × X)} {p : Ultrafilter (Multiplicative ℤ)} {A : Set X}

universe u

/-- Disjointness from all factors of arbitrary countable joinings,
the characteristic closure used in the paper. -/
def AgainstChar (C : ∀ {Y : Type u} [MeasurableSpace Y],
    Mixing.System (Multiplicative ℤ) Y → Prop)
    (Z : Mixing.System (Multiplicative ℤ) X) : Prop :=
  ∀ {ι : Type u} [Countable ι] {Y : ι → Type u} [∀ i, MeasurableSpace (Y i)]
    [∀ i, StandardBorelSpace (Y i)] (U : ∀ i, Mixing.System (Multiplicative ℤ) (Y i)),
    (∀ i, C (U i)) → ∀ {μ} (h : IsFamilyJoining U μ)
    {V : Type u} [MeasurableSpace V] [StandardBorelSpace V]
    (W : Mixing.System (Multiplicative ℤ) V), FactorMap h.system W → Mixing.Disjoint Z W

variable (S : Suspension R volume (rot a) roof)

theorem nontrivial (hl : AreaLaw S) :
    ∃ A : Set X, MeasurableSet A ∧ 0 < R.measure A ∧ R.measure A < 1 := by
  let D : Set Plane := Ioo (1/4) (1/2) ×ˢ Ioo 0 (1/4)
  have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : D ⊆ region := by
    rintro ⟨x,u⟩ ⟨⟨hx,hx'⟩,⟨hu,hu'⟩⟩
    change 1 / (4:ℝ) < x at hx
    change x < 1 / (2:ℝ) at hx'
    change u < 1 / (4:ℝ) at hu'
    change 0 < x ∧ x < 1 ∧ 0 < u ∧ u < 1 / 2 + x
    exact ⟨by linarith,by linarith,hu,by linarith⟩
  refine ⟨_,(plane_measurable S) hD,?_⟩
  rw [← Measure.map_apply (plane_measurable S) hD,show R.measure.map (plane S) = _ from hl,
    Measure.restrict_apply hD,inter_eq_self_of_subset_left hs]
  simp only [D,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact ⟨ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_lt_one.mpr (by norm_num)⟩

variable [StandardBorelSpace X]

/-- Theorem 5.6 for the special flow expressed in suspension coordinates.
The multiplier and both characteristic-closure conclusions include
nonergodic joinings. -/
theorem theorem5_6 (hl : AreaLaw S) (ha : Irrational a) :
    (∃ A : Set X, MeasurableSet A ∧ 0 < R.measure A ∧ R.measure A < 1) ∧
    (timeMap R 1).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    (∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (U : Mixing.System (Multiplicative ℤ) Y), PR U → Family.Multiplies U (timeMap R 1)) ∧
    AgainstChar (fun {_} [_] U ↦ PR U) (timeMap R 1) ∧
    AgainstChar (fun {_} [_] U ↦ FiniteLimit U) (timeMap R 1) ∧
    IsMildlyMixing (timeMap R 1).koopmanZeroRep := by
  refine ⟨nontrivial S hl,full S ha one_ne_zero,?_,?_,?_,mild S hl ha⟩
  · rintro Y mY sY U ⟨b,hb,hp⟩
    exact multipliers S hl ha U hb hp
  · intro ι cι Y mY sY U hu μ h V mV sV W F
    apply Mixing.Disjoint.symm
    refine Family.disjoint_factor ?_ h F
    intro i
    obtain ⟨b,hb,hp⟩ := hu i
    exact multipliers S hl ha _ hb hp
  · intro ι cι Y mY sY U hu μ h V mV sV W F
    apply Mixing.Disjoint.symm
    refine Family.disjoint_factor ?_ h F
    intro i
    obtain ⟨b,hb,hp⟩ := FiniteLimit.pr (hu i)
    exact multipliers S hl ha _ hb hp

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearWorld -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

namespace Model
abbrev World := T × ℝ

def zone : Set World := {z | z.2 ∈ Ico 0 (roof z.1)}
abbrev Space := ↥zone

theorem zone_measurable : MeasurableSet zone :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (roof_measurable.comp measurable_fst))

theorem embed : MeasurableEmbedding (Subtype.val : Space → World) :=
  MeasurableEmbedding.subtype_coe zone_measurable

instance : StandardBorelSpace Space :=
  zone_measurable.standardBorel

def step (a : ℝ) : Equiv.Perm World where
  toFun z := (rot a z.1,z.2 - roof z.1)
  invFun z := (z.1 - (a:T),z.2 + roof (z.1 - (a:T)))
  left_inv z := by simp [rot]
  right_inv z := by simp [rot]

def jump (a : ℝ) (n : ℤ) : World → World := ⇑((step a)^n)

def up (t : ℝ) (w : World) : World := (w.1,w.2+t)

theorem up_preserves (t : ℝ) : MeasurePreserving (up t) volume volume :=
  (MeasurePreserving.id (volume : Measure T)).prod
    (measurePreserving_add_right (volume : Measure ℝ) t)

theorem up_joint : Measurable (Function.uncurry up) :=
  measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst)

theorem up_add (s t : ℝ) (w : World) : up s (up t w) = up (s+t) w := by
  simp only [up,add_assoc,add_comm t s]

theorem step_preserves (a : ℝ) : MeasurePreserving (step a) volume volume :=
  (rot_preserving (a:T)).skew_product (g := fun x u ↦ u - roof x)
    (measurable_snd.sub (roof_measurable.comp measurable_fst))
    (Eventually.of_forall fun x ↦ (measurePreserving_sub_right volume (roof x)).map_eq)

theorem step_symm_preserves (a : ℝ) : MeasurePreserving (step a).symm volume volume := by
  let e : World ≃ᵐ World := {
    toEquiv := step a
    measurable_toFun := (step_preserves a).measurable
    measurable_invFun := (measurable_fst.sub measurable_const).prodMk
      (measurable_snd.add (roof_measurable.comp (measurable_fst.sub measurable_const))) }
  exact MeasurePreserving.symm e (step_preserves a)

theorem jump_add (a : ℝ) (m n : ℤ) (w : World) :
    jump a (m+n) w = jump a m (jump a n w) := by
  rw [jump,zpow_add]
  rfl

theorem jump_zero (a : ℝ) (w : World) : jump a 0 w = w := by
  rw [jump,zpow_zero]
  rfl

theorem jump_succ (a : ℝ) (n : ℤ) (w : World) :
    jump a (n+1) w = step a (jump a n w) := by
  rw [add_comm,jump_add,jump,zpow_one]

theorem jump_pred (a : ℝ) (n : ℤ) (w : World) :
    jump a (n-1) w = (step a).symm (jump a n w) := by
  rw [sub_eq_neg_add,jump_add,jump,zpow_neg,zpow_one]
  rfl

theorem jump_preserves (a : ℝ) (n : ℤ) : MeasurePreserving (jump a n) volume volume := by
  induction n using Int.induction_on with
  | zero =>
    rw [show jump a 0 = id from funext (jump_zero _)]
    exact MeasurePreserving.id _
  | succ i ih =>
    rw [show jump a (↑i+1) = step a ∘ jump a i from funext (jump_succ _ _)]
    exact (step_preserves _).comp ih
  | pred i ih =>
    rw [show jump a (-↑i-1) = (step a).symm ∘ jump a (-↑i) from funext (jump_pred _ _)]
    exact (step_symm_preserves _).comp ih

theorem jump_up (a : ℝ) (n : ℤ) (t : ℝ) (w : World) :
    jump a n (up t w) = up t (jump a n w) := by
  induction n using Int.induction_on with
  | zero => rw [jump_zero,jump_zero]
  | succ i ih =>
    rw [jump_succ,jump_succ,ih]
    exact Prod.ext rfl (show _ + t - _ = _ - _ + t from add_sub_right_comm _ _ _)
  | pred i ih =>
    rw [jump_pred,jump_pred,ih]
    exact Prod.ext rfl (add_right_comm _ _ _)

end Model

end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearArea -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

namespace Model

theorem region_area : volume region = 1 := by
  let f := fun x : ℝ ↦ 1/2 + x
  have hf : Continuous f := continuous_const.add continuous_id
  have hr : region = regionBetween 0 f (Ioo 0 1) := by
    ext w
    simp only [region,regionBetween,mem_ofPred_eq,mem_Ioo,Pi.zero_apply,f,and_assoc]
  have hi : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have him : IntervalIntegrable (fun x : ℝ ↦ f (1-x)) volume 0 1 :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have he : (∫ x in (0:ℝ)..1, f x) = 1 := by
    have hh := intervalIntegral.integral_add hi him
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero] at hh
    rw [show (fun x ↦ f x + f (1-x)) = (fun _ ↦ (2:ℝ)) by funext x; unfold f; ring,
      intervalIntegral.integral_const,smul_eq_mul] at hh
    linarith
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact add_nonneg (by norm_num) hx.1.le
  rw [hr,Measure.volume_eq_prod,volume_regionBetween_eq_lintegral' measurable_zero hf.measurable
    measurableSet_Ioo, sub_zero,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi.1 hn,
    ← intervalIntegral.integral_of_le zero_le_one,he,ENNReal.ofReal_one]

def law : Measure Space := volume.comap Subtype.val

theorem chart_law : law.map Subtype.val = volume.restrict zone := by
  rw [law,embed.map_comap,Subtype.range_coe]

def unwrap : World → Plane := Prod.map rep id

theorem unwrap_preserves : MeasurePreserving unwrap volume
    (volume.restrict (Ico 0 1 ×ˢ (univ : Set ℝ))) := by
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod,← Measure.restrict_prod_eq_prod_univ]
  exact rep_preserves.prod (MeasurePreserving.id _)

theorem plane_law : law.map (unwrap ∘ Subtype.val) = volume.restrict region := by
  have hm := unwrap_preserves.measurable
  let D := {p : Plane | p.2 ∈ Ico 0 (1/2 + p.1)}
  have hd : MeasurableSet D :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_const.add measurable_fst))
  have hzone : zone = unwrap ⁻¹' D := rfl
  rw [← Measure.map_map hm embed.measurable,chart_law,hzone,← Measure.restrict_map hm hd,
    unwrap_preserves.map_eq,Measure.restrict_restrict hd]
  apply Measure.restrict_congr_set
  have hx : ∀ᵐ p : Plane ∂volume, p.1 ∈ Ioo (0:ℝ) 1 ↔ p.1 ∈ Ico 0 1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ x : ℝ ∂volume, x ∈ Ioo (0:ℝ) 1 ↔ x ∈ Ico 0 1 from
        Ioo_ae_eq_Ico.mono fun _ he ↦ iff_of_eq he)
  have hu : ∀ᵐ p : Plane ∂volume, p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])
  filter_upwards [hx,hu] with p hx' hu'
  apply propext
  simp only [D,region,mem_inter_iff,mem_prod,mem_ofPred_eq,mem_univ,and_true,← hx',mem_Ioo,
    mem_Ico]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h3,h4,lt_of_le_of_ne h1 (Ne.symm hu'),h2⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h3.le,h4⟩,h1,h2⟩

instance law_probability : IsProbabilityMeasure law := by
  have hm := unwrap_preserves.measurable.comp embed.measurable
  refine ⟨?_⟩
  have he := congrArg (fun μ : Measure Plane ↦ μ univ) plane_law
  simp only [Measure.map_apply hm MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,region_area] at he
  exact he

end Model
end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearOrbit -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

namespace Model

/-- Each orbit of the skew translation on the infinite strip meets
the half-open roof domain at exactly one integer. -/
theorem orbit_meets (a : ℝ) (w : World) : ∃! n : ℤ, jump a n w ∈ zone := by
  let u := fun n ↦ (jump a n w).2
  have hs (n : ℤ) : u (n+1) = u n - roof (jump a n w).1 := by
    unfold u
    rw [jump_succ]
    rfl
  have hdec : Antitone (fun n ↦ u n + (n : ℝ)/2) := by
    apply antitone_int_of_succ_le
    intro n
    rw [hs,Int.cast_add,Int.cast_one]
    linarith [(roof_bounds (jump a n w).1).1]
  have hmono : StrictAnti u := by
    apply strictAnti_int_of_succ_lt
    intro n
    rw [hs]
    linarith [(roof_bounds (jump a n w).1).1]
  have hbd : ∃ k, ∀ n, 0 ≤ u n → n ≤ k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * u 0)
    refine ⟨(k : ℤ),fun n hn ↦ ?_⟩
    by_contra! h
    have h' := hdec (show (0 : ℤ) ≤ n by omega)
    have h'' : (k : ℝ) < n := by exact_mod_cast h
    simp only [Int.cast_zero] at h'
    linarith
  have hne : ∃ k, 0 ≤ u k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (-2 * u 0)
    refine ⟨-(k : ℤ),?_⟩
    have h' := hdec (show -(k : ℤ) ≤ 0 by omega)
    simp only [Int.cast_zero,Int.cast_neg,Int.cast_natCast] at h'
    linarith
  obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd hbd hne
  have hnext : u (k+1) < 0 := lt_of_not_ge fun h ↦ (by have := hmax _ h; omega)
  rw [hs] at hnext
  refine ⟨k,⟨hk,sub_neg.mp hnext⟩,?_⟩
  intro m hm
  have hle := hmax m hm.1
  by_contra! hne'
  have h' := hmono.antitone (show m+1 ≤ k by omega)
  rw [hs] at h'
  have hh : u m < roof (jump a m w).1 := hm.2
  linarith

def level (a : ℝ) (w : World) := (orbit_meets a w).exists.choose

def reduce (a : ℝ) (w : World) : Space :=
  ⟨jump a (level a w) w,(orbit_meets a w).exists.choose_spec⟩

theorem reduce_eq (a : ℝ) (w : World) {n : ℤ} (h : jump a n w ∈ zone) :
    (reduce a w).val = jump a n w := by
  rw [← (orbit_meets a w).unique (show jump a (level a w) w ∈ zone from (reduce a w).property) h]
  rfl

theorem reduce_id (a : ℝ) (z : Space) : reduce a z.val = z := by
  apply Subtype.ext
  rw [reduce_eq a z.val (n := 0) (by rw [jump_zero]; exact z.property),jump_zero]

theorem reduce_jump (a : ℝ) (w : World) (n : ℤ) :
    reduce a (jump a n w) = reduce a w := by
  let k := level a (jump a n w)
  have h : jump a (k+n) w ∈ zone := by
    rw [jump_add]
    exact (reduce a (jump a n w)).property
  apply Subtype.ext
  rw [reduce_eq a w h,jump_add]
  rfl

theorem reduce_preimage (a : ℝ) (A : Set Space) :
    reduce a ⁻¹' A = ⋃ n : ℤ, jump a n ⁻¹' (Subtype.val '' A) := by
  ext w
  constructor
  · intro h
    exact mem_iUnion.mpr ⟨level a w,reduce a w,h,rfl⟩
  · intro h
    obtain ⟨n,z,hz,he⟩ := mem_iUnion.mp h
    change reduce a w ∈ A
    rw [← reduce_jump a w n,← he,reduce_id]
    exact hz

theorem reduce_measurable (a : ℝ) : Measurable (reduce a) := by
  intro A hA
  rw [reduce_preimage]
  exact MeasurableSet.iUnion fun n ↦
    (jump_preserves a n).measurable (embed.measurableSet_image' hA)

end Model
end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearDescent -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

namespace Model

open scoped Function

def flow (a t : ℝ) (x : Space) := reduce a (up t x.val)

theorem flow_joint (a : ℝ) : Measurable (Function.uncurry (flow a)) :=
  (reduce_measurable a).comp (up_joint.comp
    (measurable_fst.prodMk (embed.measurable.comp measurable_snd)))

theorem flow_zero (a : ℝ) (x : Space) : flow a 0 x = x := by
  rw [flow,show up 0 x.val = x.val by simp [up],reduce_id]

theorem flow_add (a s t : ℝ) (x : Space) : flow a (s+t) x = flow a s (flow a t x) := by
  change reduce a (up (s+t) x.val) =
    reduce a (up s (jump a (level a (up t x.val)) (up t x.val)))
  rw [← jump_up,reduce_jump,up_add]

theorem tiles_disjoint (a : ℝ) :
    Pairwise (_root_.Disjoint on (fun n : ℤ ↦ jump a (-n) ⁻¹' zone)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro w hm hn
  exact hmn (neg_injective ((orbit_meets a w).unique hm hn))

theorem tiles_cover (a : ℝ) : (⋃ n : ℤ, jump a (-n) ⁻¹' zone) = univ := by
  ext w
  refine iff_true_intro ?_
  obtain ⟨n,hn⟩ := (orbit_meets a w).exists
  exact mem_iUnion.mpr ⟨-n,by rw [neg_neg]; exact hn⟩

theorem descend_area (a t : ℝ) {B : Set Space} (hB : MeasurableSet B) :
    volume (Subtype.val '' (flow a t ⁻¹' B)) = volume (Subtype.val '' B) := by
  let U := Subtype.val '' B
  let C := up t ⁻¹' U
  let D := fun n : ℤ ↦ jump a (-n) ⁻¹' zone
  let F := fun n : ℤ ↦ jump a n ⁻¹' (C ∩ D n)
  have hu : MeasurableSet U := embed.measurableSet_image' hB
  have hc : MeasurableSet C := (up_preserves t).measurable hu
  have hd (n) : MeasurableSet (D n) := (jump_preserves _ _).measurable zone_measurable
  have hf (n) : MeasurableSet (F n) := (jump_preserves _ _).measurable (hc.inter (hd n))
  have hu' : U ⊆ zone := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hF : Pairwise (_root_.Disjoint on F) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro w hm hn
    have h' (i) (hi : w ∈ F i) : jump a i (up t w) ∈ zone := by
      rw [jump_up]
      exact hu' hi.1
    exact hmn ((orbit_meets a (up t w)).unique (h' _ hm) (h' _ hn))
  have hE : Subtype.val '' (flow a t ⁻¹' B) = ⋃ n, F n := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h : up t x.val ∈ reduce a ⁻¹' B := hx
      rw [reduce_preimage] at h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      apply mem_iUnion.mpr
      refine ⟨n,?_,?_⟩
      · change up t (jump a n x.val) ∈ U
        rw [← jump_up]
        exact hn
      · change jump a (-n) (jump a n x.val) ∈ zone
        rw [← jump_add,neg_add_cancel,jump_zero]
        exact x.property
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      have hz : w ∈ zone := by
        have hz' : jump a (-n) (jump a n w) ∈ zone := hn.2
        rwa [← jump_add,neg_add_cancel,jump_zero] at hz'
      refine ⟨⟨w,hz⟩,?_,rfl⟩
      change up t w ∈ reduce a ⁻¹' B
      rw [reduce_preimage]
      refine mem_iUnion.mpr ⟨n,?_⟩
      rw [mem_preimage,jump_up]
      exact hn.1
  have hD : Pairwise (_root_.Disjoint on (fun n ↦ C ∩ D n)) :=
    fun i j hij ↦ (tiles_disjoint a hij).mono inter_subset_right inter_subset_right
  have hV (n) : volume (F n) = volume (C ∩ D n) :=
    (jump_preserves _ _).measure_preimage (hc.inter (hd n)).nullMeasurableSet
  rw [hE,measure_iUnion hF hf]
  simp_rw [hV]
  rw [← measure_iUnion hD (fun n ↦ hc.inter (hd n)),← inter_iUnion,
    show (⋃ n, D n) = univ from tiles_cover a,inter_univ]
  exact (up_preserves t).measure_preimage hu.nullMeasurableSet

end Model
end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearModel -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

namespace Model

theorem flow_preserves (a t : ℝ) : MeasurePreserving (flow a t) law law := by
  have hm : Measurable (flow a t) := (reduce_measurable a).comp
    ((up_preserves t).measurable.comp embed.measurable)
  refine ⟨hm,?_⟩
  ext B hB
  rw [Measure.map_apply hm hB,law,embed.comap_apply,embed.comap_apply]
  exact descend_area a t hB

/-- The special flow as a literal measure-preserving real action on
the half-open suspension. -/
def action (a : ℝ) : Mixing.System (Multiplicative ℝ) Space where
  measure := law
  probability := law_probability
  act g := flow a g.toAdd
  act_one := funext (flow_zero a)
  act_mul g k := funext (flow_add a g.toAdd k.toAdd)
  preserves g := flow_preserves a g.toAdd

def basePoint (x : T) : Space :=
  ⟨(x,0),le_rfl,lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (roof_bounds x).1⟩

theorem rise (a : ℝ) (x : T) (u : ℝ) (hu : u ∈ Ico 0 (roof x)) :
    (flow a u (basePoint x)).val = (x,u) := by
  rw [flow,show up u (basePoint x).val = (x,u) by simp [up,basePoint]]
  exact congrArg Subtype.val (reduce_id a ⟨(x,u),hu⟩)

theorem cross (a : ℝ) (x : T) :
    flow a (roof x) (basePoint x) = basePoint (rot a x) := by
  rw [flow,← reduce_jump a _ 1]
  have he : jump a 1 (up (roof x) (basePoint x).val) = (basePoint (rot a x)).val := by
    rw [jump,zpow_one]
    change (rot a x,0 + roof x - roof x) = (rot a x,0)
    rw [zero_add,sub_self]
  rw [he,reduce_id]

def suspension (a : ℝ) : Suspension (action a) volume (rot a) roof where
  joint := flow_joint a
  chart := Subtype.val
  embedding := embed
  base := basePoint
  base_measurable := (measurable_id.prodMk measurable_const).subtype_mk
  floor := fun _ ↦ rfl
  coords := fun x ↦ x.property
  rise := rise a
  cross := cross a
  bounded := ⟨1/2,3/2,by norm_num,fun x ↦ ⟨(roof_bounds x).1,(roof_bounds x).2.le⟩⟩
  dominated := by
    refine ⟨1,ENNReal.one_ne_top,?_⟩
    change law.map Subtype.val ≤ _
    rw [one_smul, chart_law]
    exact Measure.restrict_le_self

theorem area (a : ℝ) : AreaLaw (suspension a) := plane_law

def Z (a : ℝ) := timeMap (action a) 1

universe u

/-- Theorem 5.6 on the explicitly constructed normalized special flow.
Irrationality is the only hypothesis. -/
theorem concrete (ha : Irrational a) :
    (∃ A : Set Space, MeasurableSet A ∧ 0 < (Z a).measure A ∧ (Z a).measure A < 1) ∧
    (Z a).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    (∀ {Y : Type u} [MeasurableSpace Y] [StandardBorelSpace Y]
      (U : Mixing.System (Multiplicative ℤ) Y), PR U → Family.Multiplies U (Z a)) ∧
    AgainstChar (fun {_Y : Type u} [_] U ↦ PR U) (Z a) ∧
    AgainstChar (fun {_Y : Type u} [_] U ↦ FiniteLimit U) (Z a) ∧
    IsMildlyMixing (Z a).koopmanZeroRep :=
  theorem5_6 (suspension a) (area a) ha

theorem shear (ha : Irrational a) {q : Measure (Space × Space)}
    (h : PositiveLimit (Z a) q) : ShearBound q (asEquiv (action a)) :=
  lemma5_9 (suspension a) (area a) ha h

theorem weak_mixing (ha : Irrational a) (t : ℝ) (ht : t ≠ 0) :
    Ergodic (asEquiv (action a) t) law :=
  all_ergodic (suspension a) (area a) ha t ht

end Model
end LinearRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesLinearNoPR -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

namespace Model

/-- Absence of partial rigidity for the time-one map, even without a
bounded-type assumption on the irrational rotation. -/
theorem no_partial_rigidity (ha : Irrational a) : ¬ PR (Z a) := by
  intro hp
  obtain ⟨⟨B,hB,hb,hb'⟩,_,hm,_,_,_⟩ := concrete.{0} ha
  let U : Unit → Mixing.System (Multiplicative ℤ) Space := fun _ ↦ Z a
  let f : Space → Unit → Space := fun x _ ↦ x
  have hf : Measurable f := Measurable.of_eval fun _ ↦ measurable_id
  let μ := (Z a).measure.map f
  have hj : IsFamilyJoining U μ := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,?_,?_⟩
    · intro i
      refine ⟨measurable_pi_apply i,?_⟩
      rw [show μ = (Z a).measure.map f from rfl,Measure.map_map (measurable_pi_apply i) hf]
      exact Measure.map_id
    · intro g
      let k := fun z : Unit → Space ↦ fun i ↦ (U i).act g (z i)
      have hk : Measurable k := Measurable.of_eval fun i ↦
        ((U i).preserves g).measurable.comp (measurable_pi_apply i)
      refine ⟨hk,?_⟩
      change μ.map k = μ
      rw [show μ = (Z a).measure.map f from rfl,Measure.map_map hk hf,
        show k ∘ f = f ∘ (Z a).act g from rfl,← Measure.map_map hf ((Z a).preserves g).measurable,
        ((Z a).preserves g).map_eq]
  have hd : Mixing.Disjoint (Z a) (Z a) :=
    Family.disjoint_factor (U := U) (fun _ ↦ hm (Z a) hp) hj (hj.coordinateFactor ())
  exact (Family.identityFactor (Z a)).not_disjoint_of_event hB hb hb' hd

theorem no_partial_rigidity_sequence (ha : Irrational a) (b : ℝ) (hb : 0 < b) :
    ¬ PartialRigiditySequence (Z a) b := fun h ↦ no_partial_rigidity ha ⟨b,hb,h⟩

end Model
end LinearRoof
end LightMixing.Flow
end
end
