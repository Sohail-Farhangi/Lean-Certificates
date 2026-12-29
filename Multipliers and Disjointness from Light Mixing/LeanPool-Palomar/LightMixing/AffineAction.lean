module

public import LightMixing.GroupSupport
public import LightMixing.NoFiniteExtension
public import Mathlib.GroupTheory.Solvable

@[expose] public section

/-! ## LightMixing.GroupsAffine -/

/-! # The countable solvable affine group of the rationals -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

@[ext] structure Aff where
  scale : ℚˣ
  bias : ℚ

instance : Group Aff where
  one := ⟨1,0⟩
  mul g k := ⟨g.scale * k.scale,(g.scale : ℚ) * k.bias + g.bias⟩
  inv g := ⟨g.scale⁻¹,-((g.scale⁻¹ : ℚˣ) : ℚ) * g.bias⟩
  mul_assoc g k l := by
    apply Aff.ext
    · exact mul_assoc _ _ _
    change ((↑(g.scale * k.scale) : ℚ) * l.bias + ((g.scale : ℚ) * k.bias + g.bias)) =
      (g.scale : ℚ) * ((k.scale : ℚ) * l.bias + k.bias) + g.bias
    simp only [Units.val_mul]
    ring
  one_mul g := by
    apply Aff.ext
    · exact one_mul _
    change (↑(1 : ℚˣ) : ℚ) * g.bias + 0 = g.bias
    simp
  mul_one g := by
    apply Aff.ext
    · exact mul_one _
    change (g.scale : ℚ) * 0 + g.bias = g.bias
    simp
  inv_mul_cancel g := by
    apply Aff.ext
    · exact inv_mul_cancel _
    change ((g.scale⁻¹ : ℚˣ) : ℚ) * g.bias + -((g.scale⁻¹ : ℚˣ) : ℚ) * g.bias = 0
    ring

instance : Countable Aff := by
  have hi : Function.Injective (fun g : Aff ↦ ((g.scale : ℚ),g.bias)) :=
    fun _ _ he ↦ Aff.ext (Units.ext (congrArg Prod.fst he)) (congrArg Prod.snd he)
  exact hi.countable

def translations : Multiplicative ℚ →* Aff where
  toFun x := ⟨1,x.toAdd⟩
  map_one' := rfl
  map_mul' x y := by
    apply Aff.ext
    · exact (one_mul _).symm
    change x.toAdd + y.toAdd = (↑(1 : ℚˣ) : ℚ) * y.toAdd + x.toAdd
    simp [add_comm]

def slopes : Aff →* ℚˣ where
  toFun := Aff.scale
  map_one' := rfl
  map_mul' _ _ := rfl

theorem solvable : Group.IsSolvable Aff := by
  apply Group.isSolvable_of_ker_le_range translations slopes
  intro g hg
  exact ⟨Multiplicative.ofAdd g.bias,Aff.ext (show g.scale = 1 from hg).symm rfl⟩

def eval (g : Aff) (x : ℚ) : ℚ := g.scale * x + g.bias

@[simp] theorem eval_one (x : ℚ) : eval 1 x = x := by
  change (↑(1 : ℚˣ) : ℚ) * x + 0 = _
  simp

theorem eval_mul (g k : Aff) (x : ℚ) : eval (g*k) x = eval g (eval k x) := by
  change (↑(g.scale * k.scale) : ℚ) * x + (g.scale * k.bias + g.bias) = _
  rw [Units.val_mul]
  unfold eval
  ring

@[simp] theorem eval_cancel (g : Aff) (x : ℚ) : eval g (eval g⁻¹ x) = x := by
  rw [← eval_mul,mul_inv_cancel,eval_one]

@[simp] theorem eval_cancel' (g : Aff) (x : ℚ) : eval g⁻¹ (eval g x) = x := by
  rw [← eval_mul,inv_mul_cancel,eval_one]

theorem eval_injective (g : Aff) : Function.Injective (eval g) :=
  Function.LeftInverse.injective (g := eval g⁻¹) (eval_cancel' g)

theorem two_points {x y : ℚ} (hne : x ≠ y) {g k : Aff}
    (hx : eval g x = eval k x) (hy : eval g y = eval k y) : g = k := by
  unfold eval at hx hy
  have he : (g.scale : ℚ) = k.scale := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linarith
  exact Aff.ext (Units.ext he) (by rw [he] at hx; exact add_left_cancel hx)

def dilate (x : ℚ) (n : ℕ) : Aff :=
  ⟨Units.mk0 ((n : ℚ) + 1) (by positivity),x - ((n : ℚ) + 1) * x⟩

theorem dilate_injective (x : ℚ) : Function.Injective (dilate x) := by
  intro n m h
  have he : (n : ℚ) + 1 = (m : ℚ) + 1 := congrArg (fun g ↦ (g.scale : ℚ)) h
  exact_mod_cast add_right_cancel he

instance : Infinite Aff := Infinite.of_injective _ (dilate_injective 0)

theorem dilate_fixed (x : ℚ) (n : ℕ) : eval (dilate x n) x = x := by
  change ((n : ℚ)+1) * x + (x - ((n : ℚ)+1) * x) = _
  ring

theorem eventually_overlap (I J : Finset ℚ) :
    ∀ᶠ g in (cofinite : Filter Aff), ∀ x ∈ J, ∀ y ∈ J,
      eval g⁻¹ x ∈ I → eval g⁻¹ y ∈ I → x = y := by
  let K := fun (x y : J) (i j : I) ↦
    {g : Aff | eval g⁻¹ x = i ∧ eval g⁻¹ y = j ∧ x.val ≠ y.val}
  have hf (x y : J) (i j : I) : (K x y i j).Finite := by
    apply Set.Subsingleton.finite
    intro g hg k hk
    exact inv_injective (two_points hg.2.2 (hg.1.trans hk.1.symm) (hg.2.1.trans hk.2.1.symm))
  have hu := Set.finite_iUnion (fun x ↦ Set.finite_iUnion (fun y ↦
    Set.finite_iUnion (fun i ↦ Set.finite_iUnion (hf x y i))))
  filter_upwards [hu.compl_mem_cofinite] with g hg
  intro x hx y hy hi hj
  by_contra hn
  exact hg (mem_iUnion.mpr ⟨⟨x,hx⟩,mem_iUnion.mpr ⟨⟨y,hy⟩,mem_iUnion.mpr
    ⟨⟨_,hi⟩,mem_iUnion.mpr ⟨⟨_,hj⟩,rfl,rfl,hn⟩⟩⟩⟩)

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsFlip -/

/-! # Independent fair binary coordinates and their simultaneous flip quotient -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

open MeasureTheory.Measure

abbrev Y := ℚ → ZMod 2

def ν : Measure Y := addHaarMeasure (wholeCompact Y)

instance : IsProbabilityMeasure ν := ⟨addHaarMeasure_self (K₀ := wholeCompact Y)⟩

instance : ν.IsAddHaarMeasure := by unfold ν; infer_instance

def shift (g : Aff) : Y →+ Y where
  toFun y i := y (eval g⁻¹ i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shift_cont (g : Aff) : Continuous (shift g) :=
  continuous_pi fun _ ↦ continuous_apply _

theorem shift_surj (g : Aff) : Function.Surjective (shift g) := by
  intro y
  refine ⟨shift g⁻¹ y,?_⟩
  funext i
  change y (eval (g⁻¹)⁻¹ (eval g⁻¹ i)) = _
  rw [inv_inv,eval_cancel]

theorem shift_preserves (g : Aff) : MeasurePreserving (shift g) ν ν := by
  have hm := (shift_cont g).measurable
  have : IsProbabilityMeasure (ν.map (shift g)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have : (ν.map (shift g)).IsAddHaarMeasure :=
    isAddHaarMeasure_map_of_isFiniteMeasure ν (shift g) (shift_cont g) (shift_surj g)
  exact ⟨hm,isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

def base : Mixing.System Aff Y where
  measure := ν
  probability := inferInstance
  act g := shift g
  act_one := by funext y i; simp [shift]
  act_mul := by intro g k; funext y i; simp [shift,eval_mul]
  preserves g := shift_preserves g

/-- Normalize every sign by the sign at the origin. -/
def project (y : Y) (i : ℚ) := y i - y 0

theorem project_cont : Continuous project := by
  apply continuous_pi
  intro i
  have hi : Continuous (fun y : Y ↦ y i) := continuous_apply _
  have h0 : Continuous (fun y : Y ↦ y 0) := continuous_apply _
  exact (continuous_of_discreteTopology (f := fun p : ZMod 2 × ZMod 2 ↦ p.1 - p.2)).comp
    (hi.prodMk h0)

theorem project_iff (x y : Y) : project x = project y ↔
    ∃ c : ZMod 2, ∀ i, x i = y i + c := by
  constructor
  · intro h
    refine ⟨x 0 - y 0,fun i ↦ ?_⟩
    have hi : x i - x 0 = y i - y 0 := congrFun h i
    rw [← sub_add_cancel (x i) (x 0),hi]
    abel
  rintro ⟨c,hc⟩
  funext i
  rw [project,project,hc i,hc 0,add_sub_add_right_eq_sub]

/-- The extra coordinate at zero is almost surely zero. This formula
also gives a literal group action away from the support of the measure. -/
def quotientAct (g : Aff) (y : Y) (i : ℚ) :=
  y (eval g⁻¹ i) - y (eval g⁻¹ 0) + y 0

theorem quotient_meas (g : Aff) : Measurable (quotientAct g) := by
  apply Measurable.of_eval
  intro i
  have hp (q : ℚ) : Measurable (fun y : Y ↦ y q) := measurable_pi_apply q
  have hm := ((hp (eval g⁻¹ i)).sub (hp (eval g⁻¹ 0))).add (hp 0)
  exact hm

theorem equivariant (g : Aff) : project ∘ shift g = quotientAct g ∘ project := by
  funext y i
  simp [shift,quotientAct,project]

def law := ν.map project

instance : IsProbabilityMeasure law :=
  ⟨by rw [law,Measure.map_apply project_cont.measurable MeasurableSet.univ,
    preimage_univ,measure_univ]⟩

def quotient : Mixing.System Aff Y where
  measure := law
  probability := inferInstance
  act := quotientAct
  act_one := by funext y i; simp [quotientAct]
  act_mul := by
    intro g k
    funext y i
    simp only [quotientAct,mul_inv_rev,eval_mul,Function.comp_apply]
    abel
  preserves g := by
    refine ⟨quotient_meas g,?_⟩
    rw [law,Measure.map_map (quotient_meas g) project_cont.measurable,← equivariant,
      ← Measure.map_map project_cont.measurable (shift_cont g).measurable,
      (shift_preserves g).map_eq]

def projection : FactorMap base quotient :=
  ⟨project,⟨project_cont.measurable,rfl⟩,equivariant⟩

def Cyl : Set (Set Y) :=
  {A | MeasurableSet A ∧ ∃ I : Finset ℚ, ∀ y z : Y, (∀ i ∈ I, y i = z i) → (y ∈ A ↔ z ∈ A)}

theorem Cyl_pi : IsPiSystem Cyl := by
  rintro A ⟨hA,I,h⟩ B ⟨hB,J,k⟩ _
  refine ⟨hA.inter hB,I ∪ J,?_⟩
  intro y z he
  exact and_congr (h y z fun i hi ↦ he _ (Finset.mem_union_left _ hi))
    (k y z fun i hi ↦ he _ (Finset.mem_union_right _ hi))

theorem Cyl_univ : univ ∈ Cyl :=
  ⟨MeasurableSet.univ,∅,fun _ _ _ ↦ iff_of_true trivial trivial⟩

theorem Cyl_gen : (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom Cyl := by
  apply le_antisymm
  swap
  · apply MeasurableSpace.generateFrom_le
    exact fun _ h ↦ h.1
  let ambient := (inferInstance : MeasurableSpace Y)
  let m := MeasurableSpace.generateFrom Cyl
  have hp (d : ℚ) : @Measurable _ _ m _ (fun y : Y ↦ y d) := by
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨measurable_pi_apply _ hA,{d},fun y z h ↦ by
      change y d ∈ A ↔ z d ∈ A
      rw [h d (Finset.mem_singleton_self _)]⟩
  have hid : @Measurable _ _ m ambient (id : Y → Y) := @Measurable.of_eval _ _ _ m _ _ hp
  simpa only [measurable_iff_comap_le,MeasurableSpace.comap_id] using hid

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsGenerated -/

/-! # Support generation and the nontrivial quotient factor -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

section
variable {G X : Type*} [Group G] [MeasurableSpace X] {T : Mixing.System G X}

/-- Events invariant along the sampling ultrafilter are fixed by the limit. -/
theorem groupEvent_of_fixed {A : Set X} (hA : MeasurableSet A)
    {p : Ultrafilter G}
    (h : ∀ᶠ g in (p : Filter G), T.act g ⁻¹' A =ᵐ[T.measure] A) :
    T.groupEvent p hA =ᵐ[T.measure] A.indicator (fun _ ↦ (1 : ℝ)) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ _ ↦ (T.integrable_groupEvent p hA).integrableOn
  · exact fun _ _ _ ↦ ((integrable_const _).indicator hA).integrableOn
  intro B hB _
  rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  refine tendsto_nhds_unique (T.tendsto_groupEvent p hB hA) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with g hg
  apply measureReal_congr
  filter_upwards [hg] with x hx
  exact propext (and_congr_right fun _ ↦ (iff_of_eq hx).symm)

theorem groupSupports_of_fixed {A : Set X} (hA : MeasurableSet A)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (h : ∀ᶠ g in (p : Filter G), T.act g ⁻¹' A =ᵐ[T.measure] A) :
    MeasurableSet[T.groupSupports (freeUltrafilters G)] A := by
  apply T.groupSupports_measurableSet_of_ae_eq _ hA (T.groupSupports_measurableSet_pos _ hp hA)
  rw [eventuallyEqSet_iff]
  filter_upwards [groupEvent_of_fixed hA h] with x hx
  by_cases hxA : x ∈ A <;> simp [hx,hxA]

end

theorem generated : base.GroupGenerated (freeUltrafilters Aff) := by
  apply le_antisymm (base.groupSupports_le _)
  have h (i : ℚ) : @Measurable Y (ZMod 2) (base.groupSupports (freeUltrafilters Aff)) _ (fun y ↦ y i) := by
    intro A hA
    obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
    have hp : q.map (dilate i) ∈ freeUltrafilters Aff := by
      change (q.map (dilate i) : Filter Aff) ≤ cofinite
      rw [Ultrafilter.coe_map]
      apply (dilate_injective i).tendsto_cofinite.mono_left
      rwa [Nat.cofinite_eq_atTop]
    apply groupSupports_of_fixed (T := base) (measurable_pi_apply i hA) hp
    rw [Ultrafilter.coe_map,eventually_map]
    filter_upwards with n
    have he : eval (dilate i n)⁻¹ i = i := by
      simpa only [dilate_fixed] using eval_cancel' (dilate i n) i
    filter_upwards with y
    change (y (eval (dilate i n)⁻¹ i) ∈ A) = (y i ∈ A)
    rw [he]
  have hm : @Measurable Y Y (base.groupSupports (freeUltrafilters Aff)) _ id := @Measurable.of_eval _ _ _ (base.groupSupports (freeUltrafilters Aff)) _ _ h
  simpa only [measurable_iff_comap_le,MeasurableSpace.comap_id] using hm

def nonzero : Set Y := {y | y 1 ≠ 0}

theorem nonzero_meas : MeasurableSet nonzero :=
  (measurable_pi_apply 1 (measurableSet_singleton 0)).compl

theorem nontrivial : 0 < law nonzero ∧ law nonzero < 1 := by
  have h₁ : IsOpen nonzero := isOpen_ne_fun (continuous_apply _) continuous_const
  have h₂ : IsOpen (nonzeroᶜ) := by
    rw [show nonzeroᶜ = (fun y : Y ↦ y 1) ⁻¹' ({0} : Set (ZMod 2)) by ext; simp [nonzero]]
    exact (isOpen_discrete _).preimage (continuous_apply _)
  constructor
  · rw [law,Measure.map_apply project_cont.measurable nonzero_meas]
    apply (h₁.preimage project_cont).measure_pos ν
    refine ⟨fun i ↦ if i = 1 then 1 else 0,?_⟩
    simp [nonzero,project]
  have h₃ : 0 < law nonzeroᶜ := by
    rw [law,Measure.map_apply project_cont.measurable nonzero_meas.compl]
    exact (h₂.preimage project_cont).measure_pos ν ⟨0,by simp [nonzero,project]⟩
  rw [prob_compl_eq_one_sub nonzero_meas] at h₃
  exact tsub_pos_iff_lt.mp h₃

theorem not_disjoint : ¬ Mixing.Disjoint base quotient :=
  projection.not_disjoint_of_event nonzero_meas nontrivial.1 nontrivial.2

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsIndependence -/

/-! # Cylinder independence with one shared coordinate -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

def depends (A : Set Y) (I : Finset ℚ) : Prop :=
  ∀ u v : Y, ∀ c : ZMod 2, (∀ i ∈ I, u i = v i + c) → (u ∈ A ↔ v ∈ A)

theorem depends_pull {A : Set Y} (hA : A ∈ Cyl) : ∃ I, depends (project ⁻¹' A) I := by
  obtain ⟨_,I,hI⟩ := hA
  refine ⟨insert 0 I,fun x y c hc ↦ hI _ _ ?_⟩
  intro i hi
  rw [project,project,hc i (Finset.mem_insert_of_mem hi),hc 0 (Finset.mem_insert_self _ _),
    add_sub_add_right_eq_sub]

theorem almost_independent {A B : Set Y} (hm : MeasurableSet A) (hn : MeasurableSet B)
    {I J : Finset ℚ} (hI : depends A I) (hJ : depends B J) :
    ∀ᶠ g in (cofinite : Filter Aff), ν (A ∩ shift g ⁻¹' B) = ν A * ν B := by
  filter_upwards [eventually_overlap I J] with g hg
  let C := fun w : Y ↦ A ∩ (fun y ↦ w + shift g y) ⁻¹' B
  have he (w : Y) : ν (C w) = ν (A ∩ shift g ⁻¹' B) := by
    have hc : ∃ c, ∀ i ∈ J, eval g⁻¹ i ∈ I → w i = c := by
      by_cases h : ∃ i ∈ J, eval g⁻¹ i ∈ I
      · obtain ⟨i,hi,hi'⟩ := h
        exact ⟨w i,fun j hj hj' ↦ congrArg w (hg j hj i hi hj' hi')⟩
      exact ⟨0,fun i hi hi' ↦ (h ⟨i,hi,hi'⟩).elim⟩
    obtain ⟨c,hc⟩ := hc
    let f := fun i : ℚ ↦ if i ∈ I then (0 : ZMod 2) else w (eval g i) - c
    rw [← (measurePreserving_add_left ν f).measure_preimage
      (hm.inter ((shift_preserves g).measurable hn)).nullMeasurableSet]
    congr 1
    ext y
    refine and_congr (hI y (f+y) 0 ?_) (hJ (w + shift g y) (shift g (f+y)) c ?_)
    · intro i hi; simp [f,hi]
    intro i hi
    change w i + y (eval g⁻¹ i) = f (eval g⁻¹ i) + y (eval g⁻¹ i) + c
    by_cases he : eval g⁻¹ i ∈ I
    · simp [f,he,hc i hi he,add_comm]
    simp only [f,ite_eq_right he,eval_cancel]
    abel
  let R := {z : Y × Y | z.2 ∈ A ∧ z.1 + shift g z.2 ∈ B}
  have hr : MeasurableSet R :=
    (measurable_snd hm).inter ((measurable_fst.add ((shift_preserves g).measurable.comp measurable_snd)) hn)
  have h₁ : ν.prod ν R = ν (A ∩ shift g ⁻¹' B) := by
    rw [Measure.prod_apply hr]
    change (∫⁻ w, ν (C w) ∂ν) = _
    simp [he]
  have h₂ (y : Y) : ν ((fun w ↦ (w,y)) ⁻¹' R) = A.indicator (fun _ ↦ ν B) y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have heq : (fun w ↦ (w,y)) ⁻¹' R = (· + shift g y) ⁻¹' B := by ext; simp [R,hy]
      rw [heq]
      exact (measurePreserving_add_right ν _).measure_preimage hn.nullMeasurableSet
    · simp [Set.preimage,R,hy]
  rw [← h₁,Measure.prod_apply_symm hr]
  simp_rw [h₂]
  rw [lintegral_indicator hm,setLIntegral_const,mul_comm]

theorem quotient_cylinder {A B : Set Y} (hA : A ∈ Cyl) (hB : B ∈ Cyl) :
    ∀ᶠ g in (cofinite : Filter Aff),
      law (A ∩ quotient.act g ⁻¹' B) = law A * law B := by
  obtain ⟨I,hI⟩ := depends_pull hA
  obtain ⟨J,hJ⟩ := depends_pull hB
  have hm := project_cont.measurable
  filter_upwards [almost_independent (hm hA.1) (hm hB.1) hI hJ] with g hg
  change law (A ∩ quotientAct g ⁻¹' B) = _
  rw [law,Measure.map_apply hm (hA.1.inter ((quotient_meas g) hB.1)),
    Measure.map_apply hm hA.1, Measure.map_apply hm hB.1,preimage_inter,
    ← preimage_comp,← equivariant,preimage_comp]
  exact hg

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsQuotientMix -/

/-! # Strong mixing of the flip quotient -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

theorem mix_of_cylinders {X : Type*} [m : MeasurableSpace X] [StandardBorelSpace X]
    (T : Mixing.System Aff X) {C : Set (Set X)} (hC : IsPiSystem C)
    (hg : m = MeasurableSpace.generateFrom C) (hu : univ ∈ C)
    (hc : ∀ A ∈ C, ∀ B ∈ C, ∀ᶠ g in cofinite,
      T.measure (A ∩ T.act g ⁻¹' B) = T.measure A * T.measure B)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ T.measure (A ∩ T.act g ⁻¹' B)) cofinite
      (𝓝 (T.measure A * T.measure B)) := by
  have hm (A : Set X) (h : A ∈ C) : MeasurableSet A :=
    le_of_eq hg.symm A (MeasurableSpace.measurableSet_generateFrom h)
  rw [tendsto_iff_ultrafilter]
  intro p hp
  let r := fun g ↦ T.measure.map (fun x ↦ (x,T.act g x))
  have hf (g : Aff) : (r g).fst = T.measure := by
    change (T.measure.map (fun x ↦ (id x,T.act g x))).fst = T.measure
    rw [Measure.fst_map_prodMk measurable_id (T.preserves g).measurable,Measure.map_id]
  have hs (g : Aff) : (r g).snd = T.measure := by
    change (T.measure.map (fun x ↦ (id x,T.act g x))).snd = T.measure
    rw [Measure.snd_map_prodMk measurable_id (T.preserves g).measurable,(T.preserves g).map_eq]
  obtain ⟨q,hq,_,ht⟩ := LightMixing.Coupling.exists_rect_limit p r hf hs
  have : IsProbabilityMeasure q := ⟨by rw [← Measure.fst_univ,hq,measure_univ]⟩
  have hl (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      Tendsto (fun g ↦ T.measure (A ∩ T.act g ⁻¹' B)) (p : Filter Aff)
        (𝓝 (q (A ×ˢ B))) := by
    have he (g : Aff) : r g (A ×ˢ B) = T.measure (A ∩ T.act g ⁻¹' B) :=
      Measure.map_apply (measurable_id.prodMk (T.preserves g).measurable) (hA.prod hB)
    simpa only [he] using ht A B hA hB
  have he : q = T.measure.prod T.measure := by
    refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ)
      (Pruefer.product_generator hg hu) (hC.prod hC) (by rw [iUnion_const]) (fun _ ↦ ?_)
        (fun _ ↦ measure_ne_top _ _) ?_
    · exact ⟨univ,hu,univ,hu,by simp⟩
    rintro _ ⟨R,hR,S,hS,rfl⟩
    rw [Measure.prod_prod]
    exact tendsto_nhds_unique (hl _ _ (hm _ hR) (hm _ hS))
      (EventuallyEq.tendsto ((hc _ hR _ hS).filter_mono hp))
  simpa only [he,Measure.prod_prod] using hl A B hA hB

theorem quotient_strong (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ law (A ∩ quotient.act g ⁻¹' B)) cofinite (𝓝 (law A * law B)) :=
  mix_of_cylinders quotient Cyl_pi Cyl_gen Cyl_univ
    (fun _ h₁ _ h₂ ↦ quotient_cylinder h₁ h₂) _ _ hA hB

theorem quotient_light : quotient.GroupLight := by
  intro A B hA hB ha hb
  change 0 < law A at ha
  change 0 < law B at hb
  have h₁ : law A * law B ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have h₂ := (ENNReal.toReal_pos (mul_ne_zero ha.ne' hb.ne') h₁)
  obtain ⟨c,hc,hle⟩ := exists_between h₂
  exact ⟨c,hc,((ENNReal.tendsto_toReal h₁).comp (quotient_strong A B hA hB)).eventually
    (le_mem_nhds hle)⟩

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsCounterexample -/

/-! # Failure of the duality for a countably infinite solvable group -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

/-- All equalities below use the actual action and joining convention. -/
theorem affine_counterexample :
    Group.IsSolvable Aff ∧ base.GroupGenerated (freeUltrafilters Aff) ∧
    (∀ A B : Set Y, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ law (A ∩ quotient.act g ⁻¹' B)) cofinite (𝓝 (law A * law B))) ∧
    quotient.GroupLight ∧
    (∃ π : FactorMap base quotient, ∀ x y, π.toFun x = π.toFun y ↔
      ∃ c : ZMod 2, ∀ i, x i = y i + c) ∧
    ¬ Mixing.Disjoint base quotient ∧
    ¬ Groups.AgainstGenerated quotient (freeUltrafilters Aff) :=
  ⟨solvable,generated,quotient_strong,quotient_light,
    ⟨projection,project_iff⟩,not_disjoint,
    fun hd ↦ not_disjoint (hd Y base generated).groupSymm⟩

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsFair -/

/-! # Finite-coordinate probabilities and stabilizers in the affine example -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

/-- Every word on a finite set of indices has the product probability.
The Haar model is thus exactly the independent fair sign model. -/
theorem fair_signs (I : Finset ℚ) (v : I → ZMod 2) :
    ν {y | ∀ i : I, y i.val = v i} = ((2 : ℝ≥0∞) ^ I.card)⁻¹ := by
  let C := fun w : I → ZMod 2 ↦ {y : Y | ∀ i : I, y i.val = w i}
  have hm (w) : MeasurableSet (C w) := by
    rw [show C w = ⋂ i : I, {y : Y | y i.val = w i} by ext; simp [C]]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.val (measurableSet_singleton _)
  have he (w) : ν (C v) = ν (C w) := by
    let f := fun j : ℚ ↦ if hj : j ∈ I then w ⟨j,hj⟩ - v ⟨j,hj⟩ else 0
    rw [← (measurePreserving_add_left ν f).measure_preimage (hm w).nullMeasurableSet]
    congr 1
    ext y
    change (∀ i : I, y i.val = v i) ↔ ∀ i : I, f i.val + y i.val = w i
    apply forall_congr'
    intro i
    simp only [f,dite_eq_left i.property,Subtype.coe_eta]
    rw [sub_eq_add_neg,add_assoc,add_eq_left,neg_add_eq_zero,eq_comm]
  have hd : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun y hy hz ↦ h (funext fun k ↦ (hy k).symm.trans (hz k))
  have h : (∑ _w : I → ZMod 2, ν (C v)) = 1 := by
    have hu : (⋃ w, C w) = univ := eq_univ_of_forall fun y ↦
      mem_iUnion.mpr ⟨fun i ↦ y i.val,fun _ ↦ rfl⟩
    have hi := measure_iUnion (μ := ν) hd hm
    rw [tsum_fintype] at hi
    rw [Finset.sum_congr rfl (fun c _ ↦ he c),← hi,hu,measure_univ]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  have hn : (2 : ℝ≥0∞) ^ I.card ≠ 0 := by positivity
  change ν (C v) = _
  rw [← one_mul (ν (C v)),← ENNReal.inv_mul_cancel hn (by finiteness),mul_assoc,h,mul_one]

theorem point_stabilizer_infinite (x : ℚ) : {g : Aff | eval g x = x}.Infinite :=
  (Set.infinite_range_of_injective (dilate_injective x)).mono
    (by rintro _ ⟨n,rfl⟩; exact dilate_fixed x n)

theorem set_stabilizer_finite (I : Finset ℚ) (hI : 1 < I.card) :
    {g : Aff | I.image (eval g) = I}.Finite := by
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hI
  apply (eventually_cofinite.mp (eventually_overlap I I)).subset
  intro g hg h
  have hall (z : ℚ) (hz : z ∈ I) : eval g⁻¹ z ∈ I := by
    have he : I.image (eval g) = I := hg
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (show z ∈ I.image (eval g) by rwa [he])
    rwa [eval_cancel']
  exact hne (h x hx y hy (hall x hx) (hall y hy))

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsWalsh -/

/-! # Even Walsh functions on the flip quotient -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

def bit (u : ZMod 2) : ℝ := if u = 0 then 1 else -1

theorem bit_add (a b : ZMod 2) : bit (a+b) = bit a * bit b := by
  have ha : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases ha a with rfl|rfl <;> rcases ha b with rfl|rfl <;>
    simp [bit,show (1 : ZMod 2)+1 = 0 by decide]

theorem bit_square (a : ZMod 2) : bit a * bit a = 1 := by
  unfold bit
  split <;> norm_num

def walsh (I : Finset ℚ) (x : Y) := ∏ i ∈ I, bit (x i)

theorem walsh_meas (I : Finset ℚ) : Measurable (walsh I) :=
  I.measurable_prod (fun i _ ↦ (measurable_of_countable bit).comp (measurable_pi_apply i))

theorem walsh_add (I : Finset ℚ) (x y : Y) :
    walsh I (x+y) = walsh I x * walsh I y := by
  simp only [walsh,Pi.add_apply,bit_add,Finset.prod_mul_distrib]

theorem walsh_constant (I : Finset ℚ) (c : ZMod 2) :
    walsh I (fun _ ↦ c) = bit c ^ I.card := by simp [walsh]

theorem walsh_project (I : Finset ℚ) (hI : Even I.card) (x : Y) :
    walsh I (project x) = walsh I x := by
  have he : project x = x + fun _ ↦ -x 0 := by funext i; simp [project,sub_eq_add_neg]
  obtain ⟨k,hk⟩ := hI
  rw [he,walsh_add,walsh_constant,hk,← two_mul,pow_mul,pow_two,bit_square,one_pow,mul_one]

def spike (i : ℚ) (j : ℚ) : ZMod 2 := if j = i then 1 else 0

theorem walsh_spike (I : Finset ℚ) (i : ℚ) :
    walsh I (spike i) = if i ∈ I then -1 else 1 := by
  unfold walsh
  split_ifs with hi
  · rw [Finset.prod_eq_single_of_mem _ hi]
    · simp [bit,spike]
    · intro j _ hji
      simp [bit,spike,hji]
  apply Finset.prod_eq_one
  intro j hj
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  simp [bit,spike,hji]

theorem shift_spike (g : Aff) (i : ℚ) :
    shift g (spike (eval g⁻¹ i)) = spike i := by
  funext j
  change spike _ (eval g⁻¹ j) = _
  simp only [spike,(eval_injective g⁻¹).eq_iff]

theorem integral_shift_flip {f : Y → ℝ} (w : Y) (hf : ∀ y, f (w+y) = -f y) :
    (∫ y, f y ∂ν) = 0 := by
  have h := (measurePreserving_add_left ν w).integral_comp
    (MeasurableEquiv.addLeft w).measurableEmbedding f
  simp_rw [hf,integral_neg] at h
  linarith

theorem walsh_centered {I : Finset ℚ} (hne : I.Nonempty) (hI : Even I.card) :
    (∫ y, walsh I y ∂law) = 0 := by
  rw [law,integral_map project_cont.measurable.aemeasurable
    (walsh_meas I).aestronglyMeasurable]
  simp_rw [walsh_project I hI]
  obtain ⟨i,hi⟩ := hne
  apply integral_shift_flip (spike i)
  intro y
  simp [walsh_add,walsh_spike,hi]

theorem walsh_vanish (I J : Finset ℚ) (hI : Even I.card) (hJ : Even J.card)
    (hne : J.Nonempty) :
    ∀ᶠ g in (cofinite : Filter Aff),
      (∫ y, walsh I y * walsh J (quotient.act g y) ∂law) = 0 := by
  have hj : 1 < J.card := by
    have hp := Finset.card_pos.mpr hne
    obtain ⟨k,hk⟩ := hJ
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hj
  filter_upwards [eventually_overlap I J] with g hg
  have hex : ∃ j ∈ J, eval g⁻¹ j ∉ I := by
    by_contra! hn
    exact hxy (hg x hx y hy (hn _ hx) (hn _ hy))
  obtain ⟨j,hj,hi⟩ := hex
  have he (z : Y) : quotient.act g (project z) = project (shift g z) :=
    congrFun (equivariant g).symm z
  have hm : Measurable (fun z ↦ walsh I z * walsh J (quotient.act g z)) :=
    (walsh_meas I).mul ((walsh_meas J).comp (quotient_meas g))
  rw [law,integral_map project_cont.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [he,walsh_project I hI,walsh_project J hJ]
  apply integral_shift_flip (spike (eval g⁻¹ j))
  intro z
  rw [map_add,shift_spike,walsh_add,walsh_add,walsh_spike,walsh_spike]
  simp [hi,hj]

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsWords -/

/-! # Finite-coordinate tests are determined by Walsh coefficients -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

theorem bit_identity (a b : ZMod 2) :
    2 * (if a = b then (1 : ℝ) else 0) = 1 + bit a * bit b := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> norm_num [bit]

theorem walsh_squared (I : Finset ℚ) (x : Y) : walsh I x * walsh I x = 1 := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  simp [bit_square]

theorem walsh_toggle (J : Finset ℚ) (j : ℚ) :
    ∃ K : Finset ℚ, ∀ x, walsh K x = walsh J x * bit (x j) := by
  by_cases h : j ∈ J
  · refine ⟨J.erase j,fun x ↦ ?_⟩
    unfold walsh
    rw [← Finset.prod_erase_mul _ _ h,mul_assoc,bit_square,mul_one]
  exact ⟨insert j J,fun x ↦ by rw [walsh,Finset.prod_insert h,mul_comm]; rfl⟩

def word (I : Finset ℚ) (u : Y) : Set Y := {x | ∀ i ∈ I, x i = u i}

theorem word_meas (I : Finset ℚ) (u : Y) : MeasurableSet (word I u) := by
  rw [show word I u = ⋂ i ∈ I, {x : Y | x i = u i} by ext; simp [word]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurable_pi_apply i (measurableSet_singleton _)

theorem integrable_times_walsh {F : Y → ℝ} (hf : Integrable F ν) (I : Finset ℚ) :
    Integrable (fun y ↦ F y * walsh I y) ν := by
  refine hf.mono (hf.aestronglyMeasurable.mul (walsh_meas I).aestronglyMeasurable) ?_
  filter_upwards with y
  have he : |walsh I y| = 1 := by
    have hs := walsh_squared I y
    rw [← sq] at hs
    rcases sq_eq_one_iff.mp hs with h|h <;> simp [h]
  simp [norm_mul,he]

theorem zero_walsh_words {F : Y → ℝ} (hf : Integrable F ν)
    (hg : ∀ J, (∫ y, F y * walsh J y ∂ν) = 0) (I : Finset ℚ) (u : Y) (J : Finset ℚ) :
    (∫ y in word I u, F y * walsh J y ∂ν) = 0 := by
  induction I using Finset.induction_on generalizing J with
  | empty => simpa [word] using hg J
  | @insert j I _ ih =>
    let B := {y : Y | y j = u j}
    have hb : MeasurableSet B := measurable_pi_apply j (measurableSet_singleton _)
    have he : word (insert j I) u = word I u ∩ B := by ext; simp [word,B,and_comm]
    obtain ⟨K,hK⟩ := walsh_toggle J j
    let f := fun L y ↦ F y * walsh L y
    have h (y : Y) : 2 * B.indicator (f J) y =
        f J y + bit (u j) * f K y := by
      have hb' := bit_identity (y j) (u j)
      by_cases h : y j = u j
      · rw [ite_eq_left h] at hb'
        rw [indicator_of_mem (show y ∈ B from h)]
        unfold f
        rw [hK]
        linear_combination F y * walsh J y * hb'
      rw [ite_eq_right h] at hb'
      rw [indicator_of_notMem (show y ∉ B from h)]
      unfold f
      rw [hK]
      linear_combination F y * walsh J y * hb'
    have hi (L) : Integrable (f L) ν := integrable_times_walsh hf L
    have hh := integral_congr_ae (μ := ν.restrict (word I u)) (Eventually.of_forall h)
    rw [integral_const_mul,setIntegral_indicator hb,
      integral_add (hi J).integrableOn ((hi K).const_mul _).integrableOn,integral_const_mul] at hh
    unfold f at hh
    rw [ih J,ih K] at hh
    rw [he]
    linarith

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsWalshTotal -/

/-! # Completeness of the Walsh system on the sign quotient -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

theorem zero_walsh_cylinder {F : Y → ℝ} (hf : Integrable F ν)
    (hg : ∀ J, (∫ y, F y * walsh J y ∂ν) = 0) (A : Set Y) (hA : A ∈ Cyl) :
    (∫ y in A, F y ∂ν) = 0 := by
  obtain ⟨hm,I,hI⟩ := hA
  let C := fun w : I → ZMod 2 ↦ A ∩ {y : Y | ∀ i : I, y i.val = w i}
  have hc (w) : MeasurableSet (C w) := by
    apply hm.inter
    rw [show {y : Y | ∀ i : I, y i.val = w i} = ⋂ i : I, {y : Y | y i.val = w i} by
      ext; simp]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.val (measurableSet_singleton _)
  have hd : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i j h
    exact Set.disjoint_left.mpr fun y hy hz ↦ h (funext fun k ↦ (hy.2 k).symm.trans (hz.2 k))
  have he : A = ⋃ w, C w := by
    ext y
    constructor
    · exact fun hy ↦ mem_iUnion.mpr ⟨fun i ↦ y i.val,hy,fun _ ↦ rfl⟩
    intro hy
    obtain ⟨w,hw⟩ := mem_iUnion.mp hy
    exact hw.1
  rw [he,integral_iUnion hc hd hf.integrableOn]
  rw [tsum_fintype]
  apply Finset.sum_eq_zero
  intro w _
  rcases (C w).eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  have he' : C w = word I u := by
    ext y
    constructor
    · exact fun hy i hi ↦ (hy.2 ⟨i,hi⟩).trans (hu.2 ⟨i,hi⟩).symm
    intro hy
    exact ⟨(hI y u hy).mpr hu.1,fun i ↦ (hy i.val i.property).trans (hu.2 i)⟩
  rw [he']
  simpa [walsh] using zero_walsh_words hf hg I u ∅

theorem walsh_total {F : Y → ℝ} (hf : Integrable F ν)
    (hg : ∀ J, (∫ y, F y * walsh J y ∂ν) = 0) :
    F =ᵐ[ν] 0 := by
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro A hA _
  have hu : (∫ y, F y ∂ν) = 0 := by simpa [walsh] using hg ∅
  induction A,hA using MeasurableSpace.induction_on_inter Cyl_gen Cyl_pi with
  | empty => simp
  | basic A h => exact zero_walsh_cylinder hf hg A h
  | compl d hm ih => rw [setIntegral_compl hm hf,hu,ih (measure_lt_top _ _),sub_zero]
  | iUnion d hd hm ih =>
    rw [integral_iUnion hm hd hf.integrableOn]
    simp only [fun i ↦ ih i (measure_lt_top _ _),tsum_zero]

/-- Vanishing of the coefficients of the even Walsh functions, including
the empty set, forces an integrable function on the quotient to vanish. -/
theorem even_walsh_total {F : Y → ℝ} (hm : Measurable F) (hf : Integrable F law)
    (hg : ∀ J : Finset ℚ, Even J.card → (∫ y, F y * walsh J y ∂law) = 0) :
    F =ᵐ[law] 0 := by
  let f := F ∘ project
  have hi : Integrable f ν := (projection.preserves.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : f =ᵐ[ν] 0 := by
    apply walsh_total hi
    intro J
    by_cases h : Even J.card
    · have ht := hg J h
      have hm' : Measurable (fun y ↦ F y * walsh J y) := hm.mul (walsh_meas J)
      rw [law,integral_map project_cont.measurable.aemeasurable hm'.aestronglyMeasurable] at ht
      simpa only [walsh_project J h,Function.comp_def,f] using ht
    let w : Y := fun _ ↦ 1
    apply integral_shift_flip w
    intro y
    have hp : project (w+y) = project y := (project_iff _ _).mpr
      ⟨1,fun i ↦ add_comm (1 : ZMod 2) (y i)⟩
    have hw : walsh J w = -1 := by
      rw [show w = fun _ ↦ (1 : ZMod 2) from rfl,walsh_constant]
      simp [bit,(Nat.not_even_iff_odd.mp h).neg_one_pow]
    simp [f,hp,walsh_add,hw]
  rw [law]
  exact (ae_map_iff project_cont.measurable.aemeasurable
    (measurableSet_eq_fun hm measurable_const)).mpr he

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsWalshBasis -/

/-! # The complete real orthonormal Walsh system of the quotient -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

/-- The empty set indexes the constant vector. Every other even set
indexes a centered vector. -/
abbrev EvenSet := {I : Finset ℚ // Even I.card}

theorem walsh_mem (I : Finset ℚ) : MemLp (walsh I) 2 law := by
  apply MemLp.of_bound (walsh_meas I).aestronglyMeasurable 1
  filter_upwards with y
  have he := walsh_squared I y
  rw [← sq] at he
  rcases sq_eq_one_iff.mp he with h|h <;> simp [h]

def basis (i : EvenSet) : Lp ℝ 2 law := (walsh_mem i.val).toLp _

theorem basis_coe (i : EvenSet) : ⇑(basis i) =ᵐ[law] walsh i.val :=
  (walsh_mem i.val).coeFn_toLp

theorem walsh_orthogonal (I J : Finset ℚ) (hi : Even I.card) (hj : Even J.card) (hne : I ≠ J) :
    (∫ y, walsh I y * walsh J y ∂law) = 0 := by
  have hm : Measurable (fun y ↦ walsh I y * walsh J y) := (walsh_meas I).mul (walsh_meas J)
  rw [law,integral_map project_cont.measurable.aemeasurable hm.aestronglyMeasurable]
  simp_rw [walsh_project I hi,walsh_project J hj]
  obtain ⟨k,hk⟩ : ∃ k, ¬(k ∈ I ↔ k ∈ J) :=
    not_forall.mp (fun h ↦ hne (Finset.ext h))
  apply integral_shift_flip (spike k)
  intro y
  rw [walsh_add,walsh_add,walsh_spike,walsh_spike]
  by_cases h₁ : k ∈ I
  · have h₂ : k ∉ J := fun h ↦ hk (iff_of_true h₁ h)
    simp [h₁,h₂]
  have h₂ : k ∈ J := by
    by_contra h
    exact hk (iff_of_false h₁ h)
  simp [h₁,h₂]

theorem walsh_orthonormal : Orthonormal ℝ basis := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [L2.inner_def]
  have he : (∫ y, inner ℝ (basis i y) (basis j y) ∂law) =
      ∫ y, walsh i.val y * walsh j.val y ∂law := by
    apply integral_congr_ae
    filter_upwards [basis_coe i,basis_coe j] with y hi hj
    rw [Real.inner_apply,hi,hj]
  rw [he]
  split_ifs with h
  · subst j
    simp [walsh_squared]
  exact walsh_orthogonal i.val j.val i.property j.property (fun he ↦ h (Subtype.ext he))

theorem walsh_complete :
    (Submodule.span ℝ (Set.range basis)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff,eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 law).symm
  apply even_walsh_total (Lp.stronglyMeasurable f).measurable
    ((Lp.memLp f).integrable (by norm_num))
  intro I hI
  let i : EvenSet := ⟨I,hI⟩
  have hu := (Submodule.mem_orthogonal _ _).mp hf (basis i) (Submodule.subset_span ⟨i,rfl⟩)
  rw [L2.inner_def] at hu
  refine (integral_congr_ae ?_).trans hu
  filter_upwards [basis_coe i] with y hy
  rw [Real.inner_apply,hy,mul_comm]

end LightMixing.AffineQ
end
end

/-! ## LightMixing.GroupsNoncommuting -/

/-! # An escaping limit which does not commute with the action -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.AffineQ

open Mixing
open scoped Mixing Classical

def zeroAt (d : ℚ) : Set Y := {x | x d = 0}

theorem zeroAt_meas (d : ℚ) : MeasurableSet (zeroAt d) :=
  measurable_pi_apply d (measurableSet_singleton 0)

def vector (d : ℚ) := groupIndicator base (zeroAt_meas d)

theorem forward_vector (g : Aff) (d : ℚ) :
    base.forwardUnitary g (vector d) = vector (eval g⁻¹ d) := by
  change Lp.compMeasurePreserving _ (base.preserves g) (vector d) = _
  rw [vector,groupIndicator,Lp.indicatorConstLp_compMeasurePreserving]
  rfl

theorem zero_at_one : ν.real (zeroAt 1) = 1 / 2 := by
  have he := fair_signs {1} (fun _ ↦ 0)
  rw [show {y : Y | ∀ i : ↥({1} : Finset ℚ), y i.val = 0} = zeroAt 1 by
    ext; simp [zeroAt]] at he
  rw [measureReal_def,he]
  norm_num

theorem two_zeros {k : ℚ} (hk : 1 ≠ k) :
    ν.real (zeroAt 1 ∩ zeroAt k) = 1 / 4 := by
  have he := fair_signs {1,k} (fun _ ↦ 0)
  rw [show {y : Y | ∀ i : ↥({1,k} : Finset ℚ), y i.val = 0} =
      zeroAt 1 ∩ zeroAt k by ext; simp [zeroAt]] at he
  rw [measureReal_def,he]
  norm_num [hk]

theorem moved_one {n : ℕ} (hn : 0 < n) : 1 ≠ eval (dilate 0 n)⁻¹ 1 := by
  intro h
  have he := congrArg (eval (dilate 0 n)) h
  rw [eval_cancel] at he
  change ((n : ℚ)+1)*1 + (0 - ((n : ℚ)+1)*0) = 1 at he
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn
  linarith

/-- The stabilizer ultrafilter fixes the zeroth coordinate, whereas
the first coordinate has independent self-correlations along it. -/
theorem noncommuting_limit :
    ∃ p ∈ freeUltrafilters Aff, ∃ (g : Aff) (v : Lp ℂ 2 base.measure),
      base.forwardUnitary g (base.groupLimit p v) ≠
        base.groupLimit p (base.forwardUnitary g v) := by
  obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  let p := q.map (dilate 0)
  have hp : p ∈ freeUltrafilters Aff := by
    change (q.map (dilate 0) : Filter Aff) ≤ cofinite
    rw [Ultrafilter.coe_map]
    apply (dilate_injective 0).tendsto_cofinite.mono_left
    rwa [Nat.cofinite_eq_atTop]
  have hz : base.groupLimit p (vector 0) = vector 0 := by
    apply ext_inner_left ℂ
    intro w
    apply tendsto_nhds_unique (base.groupLimit_coeff p w (vector 0))
    rw [show (p : Filter Aff) = Filter.map (dilate 0) (q : Filter ℕ) from Ultrafilter.coe_map _ _,
      Filter.tendsto_map'_iff]
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have h : eval (dilate 0 n)⁻¹ 0 = 0 := by
      simpa only [dilate_fixed] using eval_cancel' (dilate 0 n) 0
    simp only [Function.comp_apply,forward_vector,h]
  let g := (translations (Multiplicative.ofAdd 1))⁻¹
  have hg : eval g⁻¹ 0 = 1 := by
    unfold g
    rw [inv_inv]
    change (↑(1 : ℚˣ) : ℚ) * 0 + 1 = 1
    ring
  refine ⟨p,hp,g,vector 0,?_⟩
  intro he
  rw [hz,forward_vector,hg] at he
  have ht := base.groupLimit_coeff p (vector 1) (vector 1)
  rw [← he] at ht
  have hl : Tendsto (fun a ↦ inner ℂ (vector 1) (base.forwardUnitary a (vector 1)))
      (p : Filter Aff) (𝓝 ((1 : ℂ) / 4)) := by
    rw [show (p : Filter Aff) = Filter.map (dilate 0) (q : Filter ℕ) from Ultrafilter.coe_map _ _,
      Filter.tendsto_map'_iff]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_gt_atTop 0).filter_mono hq] with n hn
    simp only [Function.comp_apply,vector,forwardUnitary_event_coeff]
    change _ = (ν.real (zeroAt 1 ∩ zeroAt (eval (dilate 0 n)⁻¹ 1)) : ℂ)
    rw [two_zeros (moved_one hn)]
    norm_num
  have hi : inner ℂ (vector 1) (vector 1) = (1 : ℂ)/2 := by
    unfold vector groupIndicator
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one,inter_self]
    change (ν.real (zeroAt 1) : ℂ) = _
    rw [zero_at_one]
    norm_num
  have heq := tendsto_nhds_unique ht hl
  rw [hi] at heq
  norm_num at heq

theorem not_commutative : ¬ IsMulCommutative Aff := by
  intro h
  obtain ⟨p,_,g,v,hn⟩ := noncommuting_limit
  have he : (fun k : Aff ↦ g⁻¹ * k * g) = id := by
    funext k
    change g⁻¹ * k * g = k
    rw [mul_assoc,h.is_comm.comm k g,inv_mul_cancel_left]
  exact hn (by rw [base.groupLimit_conjugate,he,Ultrafilter.map_id])

end LightMixing.AffineQ
end
end
