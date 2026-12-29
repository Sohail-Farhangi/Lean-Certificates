module

public import LightMixing.ReplacementJoining
public import LightMixing.SupportDegreeBound
public import LightMixing.TwoPointExtensions
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.DegreePruefer -/

/-! # The Prüfer 2-group, its involution and its countable direct sum -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

abbrev Circle₁ := AddCircle (1 : ℝ)

def dyadic : AddSubgroup Circle₁ where
  carrier := {x | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn⟩ ⟨m,hm⟩
    refine ⟨n+m,?_⟩
    rw [smul_add,pow_add,mul_smul _ _ y,hm,smul_zero,add_zero,mul_comm,mul_smul,hn,smul_zero]
  neg_mem' := by
    rintro x ⟨n,hn⟩
    exact ⟨n,by rw [smul_neg,hn,neg_zero]⟩

abbrev D := ↥dyadic

theorem killed (x : D) : ∃ n : ℕ, (2 ^ n : ℕ) • x = 0 := by
  obtain ⟨n,hn⟩ := x.property
  exact ⟨n,Subtype.ext hn⟩

theorem finite_torsion {n : ℕ} (hn : 0 < n) : {x : D | n • x = 0}.Finite := by
  apply ((AddCircle.finite_torsion (1 : ℝ) hn).preimage
    (f := fun x : D ↦ x.val) Subtype.val_injective.injOn).subset
  exact fun _ hx ↦ congrArg Subtype.val (show _ = (0 : D) from hx)

instance : Countable D := by
  have h : (univ : Set D).Countable := by
    apply (countable_iUnion fun n : ℕ ↦ (finite_torsion (by positivity : 0 < (2 : ℕ)^n)).countable).mono
    exact fun x _ ↦ mem_iUnion.mpr (killed x)
  exact countable_univ_iff.mp h

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def h : D :=
  ⟨((1/2 : ℝ) : Circle₁),1,by
    rw [pow_one,two_nsmul,← AddCircle.coe_add,show (1:ℝ)/2+1/2=1 by norm_num,AddCircle.coe_period]⟩

theorem h_ne : h ≠ 0 := by
  intro e
  have he : ((1 / 2 : ℝ) : Circle₁) = 0 := congrArg Subtype.val e
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)] at he
  norm_num at he

theorem twice_h : h + h = 0 := by
  apply Subtype.ext
  change ((1/2 : ℝ) : Circle₁) + ((1/2 : ℝ) : Circle₁) = 0
  rw [← AddCircle.coe_add,show (1:ℝ)/2+1/2=1 by norm_num,AddCircle.coe_period]

theorem order_two {x : D} (hx : (2 : ℕ) • x = 0) : x = 0 ∨ x = h := by
  have e : (2 : ℕ) • x.val = 0 := congrArg Subtype.val hx
  obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp e
  rcases (by omega : m = 0 ∨ m = 1) with rfl|rfl
  · left; apply Subtype.ext; simpa using he.symm
  · right; apply Subtype.ext; simpa [h] using he.symm

theorem hits_h {x : D} (hx : x ≠ 0) : ∃ n : ℕ, n • x = h := by
  let H := killed x
  have hp : Nat.find H ≠ 0 := by
    intro he
    have := Nat.find_spec H
    rw [he,pow_zero,one_smul] at this
    exact hx this
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have hl := Nat.find_min H (by omega : m < Nat.find H)
  have ht := Nat.find_spec H
  rw [hm,pow_succ',mul_smul] at ht
  exact ⟨_,(order_two ht).resolve_left hl⟩

theorem half (x : D) : ∃ y : D, (2 : ℕ) • y = x := by
  obtain ⟨n,hn⟩ := x.property
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ)) x.val
  let y : Circle₁ := ((a/2 : ℝ) : Circle₁)
  have he : (2 : ℕ) • y = x.val := by
    rw [two_nsmul,← ha]
    change ((a/2 : ℝ) : Circle₁) + ((a/2 : ℝ) : Circle₁) = (a : Circle₁)
    rw [← AddCircle.coe_add,add_halves]
  have hy : y ∈ dyadic := ⟨n+1,by rw [pow_succ,mul_smul,he,hn]⟩
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

theorem divisible (x : D) (n : ℕ) (hn : 0 < n) : ∃ y : D, n • y = x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m,rfl⟩|ho
    · obtain ⟨z,hz⟩ := ih m (by omega) (by omega)
      obtain ⟨y,hy⟩ := half z
      exact ⟨y,by rw [← mul_two,mul_smul,hy,hz]⟩
    obtain ⟨k,hk⟩ := killed x
    obtain ⟨a,b,hb⟩ := ((Nat.coprime_two_right.mpr ho).pow_right k).isCoprime
    have e := congrArg (fun i : ℤ ↦ i • x) hb
    simp only [add_smul,mul_smul,natCast_zsmul,hk,smul_zero,add_zero,one_smul] at e
    exact ⟨a • x, by rw [smul_comm]; exact e⟩

abbrev Tail := ℕ →₀ D
abbrev GroupSum := Multiplicative (D × Tail)
abbrev Shift := Multiplicative D

theorem shift_divisible (d : Shift) (n : ℕ) (hn : 0 < n) : ∃ y : Shift, y ^ n = d := by
  obtain ⟨y,hy⟩ := divisible d.toAdd n hn
  exact ⟨Multiplicative.ofAdd y,by apply Multiplicative.toAdd.injective; simpa using hy⟩

theorem sum_divisible (g : GroupSum) (n : ℕ) (hn : 0 < n) :
    ∃ a : GroupSum, a ^ n = g := by
  obtain ⟨d,hd⟩ := divisible g.toAdd.1 n hn
  let v := g.toAdd.2
  choose f hf using fun j ↦ divisible (v j) n hn
  let w := Finsupp.onFinset v.support (fun j ↦ if j ∈ v.support then f j else 0)
    (by intro j; by_cases hj : j ∈ v.support <;> simp [hj])
  have hw : n • w = v := by
    ext j
    by_cases hj : j ∈ v.support
    · simp [w,Finsupp.mem_support_iff.mp hj,hf]
    · simp [w,Finsupp.notMem_support_iff.mp hj]
  refine ⟨Multiplicative.ofAdd (d,w),?_⟩
  apply Multiplicative.toAdd.injective
  simp [hd,hw,v]

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeCharacters -/

/-! # Compact parameter group of homomorphisms out of the tail -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

instance : Countable Tail := by
  let f := fun v : Tail ↦ v.support.image (fun i ↦ (i,v i))
  have h (v : Tail) (i : ℕ) (d : D) : (i,d) ∈ f v ↔ v i ≠ 0 ∧ v i = d := by
    simp [f]
  apply Function.Injective.countable (f := f)
  intro u v he
  apply Finsupp.ext
  intro i
  by_cases hv : v i = 0
  · by_contra hn
    apply (h v i (u i)).mp (he ▸ (h u i (u i)).mpr ⟨by rwa [hv] at hn,rfl⟩) |>.1
    exact hv
  · exact ((h u i (v i)).mp (he.symm ▸ (h v i (v i)).mpr ⟨hv,rfl⟩)).2

instance : Countable Shift := Multiplicative.ofAdd.surjective.countable
instance : Countable GroupSum := Multiplicative.ofAdd.surjective.countable

theorem tail_order (v : Tail) : ∃ n : ℕ, 0 < n ∧ n • v = 0 := by
  choose f hf using fun j ↦ killed (v j)
  let n := v.support.sup f
  refine ⟨2^n,by positivity,?_⟩
  ext j
  rw [Finsupp.smul_apply,Finsupp.zero_apply]
  by_cases hj : j ∈ v.support
  · have hl : f j ≤ n := Finset.le_sup hj
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    rw [hk,pow_add,mul_comm,mul_smul,hf,smul_zero]
  · rw [Finsupp.notMem_support_iff.mp hj,smul_zero]

/-- Characters take values in D, because the domain is 2-primary.
Working with the full homomorphism group avoids selecting coordinates
in a particular presentation of the 2-adic integers. -/
def characters : AddSubgroup (Tail → D) where
  carrier := {f | ∀ u v, f (u+v) = f u + f v}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg u v
    simp only [Pi.add_apply,hf u v,hg u v]
    abel
  neg_mem' := by
    intro f hf u v
    simp [hf u v,add_comm]

abbrev Ω := ↥characters

def evaluate (ω : Ω) : Tail →+ D where
  toFun := ω.val
  map_add' := ω.property
  map_zero' := by simpa using ω.property 0 0

theorem characters_closed : IsClosed (characters : Set (Tail → D)) := by
  rw [show (characters : Set (Tail → D)) =
    ⋂ u, ⋂ v, {f | f (u+v) = f u + f v} by ext; simp [characters]]
  exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
    isClosed_eq (continuous_apply _) ((show Continuous (fun f : Tail → D ↦ f u) from continuous_apply u).add (continuous_apply v))

instance : CompactSpace Ω := by
  choose n hn h using tail_order
  let S := fun v : Tail ↦ {x : D | n v • x = 0}
  have hc : IsCompact (univ.pi S) := isCompact_univ_pi fun v ↦ (finite_torsion (hn v)).isCompact
  apply isCompact_iff_compactSpace.mp
  apply hc.of_isClosed_subset characters_closed
  intro f hf v _
  change n v • evaluate ⟨f,hf⟩ v = 0
  rw [← map_nsmul,h,map_zero]

instance : StandardBorelSpace Ω := characters_closed.measurableSet.standardBorel

def ρ : Measure Ω := addHaarMeasure (wholeCompact Ω)

instance : IsProbabilityMeasure ρ := ⟨addHaarMeasure_self (K₀ := wholeCompact Ω)⟩

instance : ρ.IsAddHaarMeasure := by unfold ρ; infer_instance

def twist (j n : ℕ) : Ω :=
  ⟨fun v ↦ n • v j,fun u v ↦ by simp only [Finsupp.add_apply,smul_add]⟩

def ψ (ω : Ω) : GroupSum →* Shift where
  toFun g := Multiplicative.ofAdd (g.toAdd.1 + evaluate ω g.toAdd.2)
  map_one' := by simp
  map_mul' := by intros; apply Multiplicative.toAdd.injective; simp; abel

def split : Shift →* GroupSum where
  toFun d := Multiplicative.ofAdd (d.toAdd,0)
  map_one' := by simp
  map_mul' := by intros; apply Multiplicative.toAdd.injective; simp

theorem split_ψ (ω : Ω) : Function.RightInverse split (ψ ω) := by
  intro d; simp [ψ,split]

theorem ψ_twist (ω : Ω) (g : GroupSum) (j n : ℕ) :
    (ψ (twist j n + ω) g).toAdd = (ψ ω g).toAdd + n • g.toAdd.2 j := by
  change g.toAdd.1 + (n • g.toAdd.2 j + ω.val g.toAdd.2) =
    g.toAdd.1 + ω.val g.toAdd.2 + n • g.toAdd.2 j
  abel

theorem ψ_meas (g : GroupSum) : Measurable (fun ω ↦ (ψ ω g).toAdd) :=
  measurable_const.add ((measurable_pi_apply _).comp measurable_subtype_coe)

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeBernoulli -/

/-! # The fair Bernoulli shift and its finite coordinates -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

instance : Infinite Shift := by
  constructor
  intro hf
  obtain ⟨a,ha⟩ := shift_divisible (Multiplicative.ofAdd h) (Nat.card Shift) Nat.card_pos
  rw [pow_card_eq_one'] at ha
  exact h_ne (congrArg Multiplicative.toAdd ha.symm)

abbrev Y := D → ZMod 2

def ν : Measure Y := addHaarMeasure (wholeCompact Y)

instance : IsProbabilityMeasure ν := ⟨addHaarMeasure_self (K₀ := wholeCompact Y)⟩

instance : ν.IsAddHaarMeasure := by unfold ν; infer_instance

def shift (d : D) : Y →+ Y where
  toFun y i := y (d+i)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem shift_cont (d : D) : Continuous (shift d) :=
  continuous_pi fun i ↦ continuous_apply (d+i)

theorem shift_surj (d : D) : Function.Surjective (shift d) := by
  intro y
  refine ⟨shift (-d) y,?_⟩
  funext i
  change y (-d + (d+i)) = _
  rw [neg_add_cancel_left]

theorem shift_preserves (d : D) : MeasurePreserving (shift d) ν ν := by
  have hm := (shift_cont d).measurable
  have : IsProbabilityMeasure (ν.map (shift d)) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have : (ν.map (shift d)).IsAddHaarMeasure :=
    isAddHaarMeasure_map_of_isFiniteMeasure ν (shift d) (shift_cont d) (shift_surj d)
  exact ⟨hm,isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

def bernoulli : Mixing.System Shift Y where
  measure := ν
  probability := inferInstance
  act g := shift g.toAdd
  act_one := by funext y i; simp [shift]
  act_mul := by intro a b; funext y i; simp [shift,add_left_comm,add_comm]
  preserves g := shift_preserves _

def Cyl : Set (Set Y) :=
  {A | MeasurableSet A ∧ ∃ I : Finset D, ∀ y z : Y, (∀ i ∈ I, y i = z i) → (y ∈ A ↔ z ∈ A)}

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
  have hp (d : D) : @Measurable _ _ m _ (fun y : Y ↦ y d) := by
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨measurable_pi_apply _ hA,{d},fun y z h ↦ by
      change y d ∈ A ↔ z d ∈ A
      rw [h d (Finset.mem_singleton_self _)]⟩
  have hid : @Measurable _ _ m ambient (id : Y → Y) := @Measurable.of_eval _ _ _ m _ _ hp
  simpa only [measurable_iff_comap_le,MeasurableSpace.comap_id] using hid

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeBernoulliMix -/

/-! # Eventual independence of separated cylinder tests -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

theorem bernoulli_cylinder {A B : Set Y} (hA : A ∈ Cyl) (hB : B ∈ Cyl) :
    ∀ᶠ g in (cofinite : Filter Shift),
      ν (A ∩ bernoulli.act g ⁻¹' B) = ν A * ν B := by
  obtain ⟨hm,I,hI⟩ := hA
  obtain ⟨hn,J,hJ⟩ := hB
  let E := (I ×ˢ J).image fun z ↦ Multiplicative.ofAdd (z.1 - z.2)
  filter_upwards [E.finite_toSet.compl_mem_cofinite] with g hg
  let d := g.toAdd
  have hdis (i : D) (hi : i ∈ J) : d+i ∉ I := by
    intro h
    apply hg
    exact Finset.mem_image.mpr ⟨(d+i,i),Finset.mem_product.mpr ⟨h,hi⟩,by simp [d]⟩
  let C := fun w : Y ↦ A ∩ (fun y ↦ w + shift d y) ⁻¹' B
  have he (w : Y) : ν (C w) = ν (A ∩ bernoulli.act g ⁻¹' B) := by
    let f := fun i : D ↦ if i ∈ I then (0 : ZMod 2) else w (i-d)
    rw [← (measurePreserving_add_left ν f).measure_preimage
      (hm.inter ((bernoulli.preserves g).measurable hn)).nullMeasurableSet]
    congr 1
    ext y
    refine and_congr (hI y (f+y) ?_) (hJ (w + shift d y) (shift d (f+y)) ?_)
    · intro i hi; simp [f,hi]
    · intro i hi
      change w i + y (d+i) = f (d+i) + y (d+i)
      simp [f,hdis i hi]
  let R := {z : Y × Y | z.2 ∈ A ∧ z.1 + shift d z.2 ∈ B}
  have hr : MeasurableSet R :=
    (measurable_snd hm).inter ((measurable_fst.add ((shift_preserves d).measurable.comp measurable_snd)) hn)
  have h₁ : ν.prod ν R = ν (A ∩ bernoulli.act g ⁻¹' B) := by
    rw [Measure.prod_apply hr]
    change (∫⁻ w, ν (C w) ∂ν) = _
    simp [he]
  have h₂ (y : Y) : ν ((fun w ↦ (w,y)) ⁻¹' R) = A.indicator (fun _ ↦ ν B) y := by
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have heq : (fun w ↦ (w,y)) ⁻¹' R = (· + shift d y) ⁻¹' B := by ext; simp [R,hy]
      rw [heq]
      exact (measurePreserving_add_right ν _).measure_preimage hn.nullMeasurableSet
    · simp [Set.preimage,R,hy]
  rw [← h₁,Measure.prod_apply_symm hr]
  simp_rw [h₂]
  rw [lintegral_indicator hm,setLIntegral_const,mul_comm]

theorem product_generator {X : Type*} [m : MeasurableSpace X] {C : Set (Set X)}
    (h : m = MeasurableSpace.generateFrom C) (hu : univ ∈ C) :
    (inferInstance : MeasurableSpace (X × X)) =
      MeasurableSpace.generateFrom (image2 (· ×ˢ ·) C C) := by
  have hs : IsCountablySpanning C := ⟨fun _ ↦ univ,fun _ ↦ hu,by rw [iUnion_const]⟩
  exact (show (inferInstance : MeasurableSpace (X × X)) =
    @Prod.instMeasurableSpace X X (MeasurableSpace.generateFrom C) (MeasurableSpace.generateFrom C)
    by rw [← h]).trans (generateFrom_prod_eq hs hs)

theorem mix_of_cylinders {X : Type*} [m : MeasurableSpace X] [StandardBorelSpace X]
    (T : Mixing.System Shift X) {C : Set (Set X)} (hC : IsPiSystem C)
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
  obtain ⟨q,hq⟩ := T.exists_limitCoupling p
  let _ := hq.joining.probability
  have he : q = T.measure.prod T.measure := by
    refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ)
      (product_generator hg hu) (hC.prod hC) (by rw [iUnion_const]) (fun _ ↦ ?_)
        (fun _ ↦ measure_ne_top _ _) ?_
    · exact ⟨univ,hu,univ,hu,by simp⟩
    rintro _ ⟨R,hR,S,hS,rfl⟩
    rw [Measure.prod_prod]
    exact tendsto_nhds_unique (hq.limit _ _ (hm _ hR) (hm _ hS))
      (EventuallyEq.tendsto ((hc _ hR _ hS).filter_mono hp))
  simpa only [he,Measure.prod_prod] using hq.limit A B hA hB

theorem bernoulli_mixing (A B : Set Y) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ ν (A ∩ bernoulli.act g ⁻¹' B)) cofinite (𝓝 (ν A * ν B)) :=
  mix_of_cylinders bernoulli Cyl_pi Cyl_gen Cyl_univ
    (fun _ h₁ _ h₂ ↦ bernoulli_cylinder h₁ h₂) _ _ hA hB

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeBernoulliSquare -/

/-! # Ergodicity of the diagonal shift and nontriviality of the involution -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

theorem bernoulli_square_ergodic : (bernoulli.prod bernoulli).IsErgodic := by
  let T := bernoulli.prod bernoulli
  let C := image2 (· ×ˢ ·) Cyl Cyl
  have hs : ∀ A ∈ C, ∀ B ∈ C, ∀ᶠ g in cofinite,
      T.measure (A ∩ T.act g ⁻¹' B) = T.measure A * T.measure B := by
    rintro _ ⟨A,hA,B,hB,rfl⟩ _ ⟨E,hE,F,hF,rfl⟩
    filter_upwards [bernoulli_cylinder hA hE,bernoulli_cylinder hB hF] with g hu hv
    change ν.prod ν ((A ×ˢ B) ∩ Prod.map (bernoulli.act g) (bernoulli.act g) ⁻¹' (E ×ˢ F)) =
      ν.prod ν (A ×ˢ B) * ν.prod ν (E ×ˢ F)
    rw [preimage_prod_map_prod,prod_inter_prod,Measure.prod_prod,Measure.prod_prod,
      Measure.prod_prod,hu,hv]
    ac_rfl
  intro A hA hi
  have ht := mix_of_cylinders T (Cyl_pi.prod Cyl_pi) (product_generator Cyl_gen Cyl_univ)
    ⟨univ,Cyl_univ,univ,Cyl_univ,by simp⟩ hs Aᶜ A hA.compl hA
  have hz (g : Shift) : T.measure (Aᶜ ∩ T.act g ⁻¹' A) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [eventuallyEqSet_iff.mp (hi g)] with x hx h
    exact h.1 (hx.mp h.2)
  simp_rw [hz] at ht
  have he : T.measure Aᶜ * T.measure A = 0 := tendsto_nhds_unique ht tendsto_const_nhds
  rw [eventuallyEmptyOrUniv_iff]
  rcases mul_eq_zero.mp he with hu|ha
  · exact Or.inl (by simpa using measure_eq_zero_iff_ae_notMem.mp hu)
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp ha)

def invol : Shift := Multiplicative.ofAdd h

theorem invol_sq : invol * invol = 1 := by
  apply Multiplicative.toAdd.injective
  exact twice_h

theorem shift_nontrivial : ¬ bernoulli.act invol =ᵐ[ν] id := by
  let E := {y : Y | shift h y ≠ y}
  have ho : IsOpen E := isOpen_ne_fun (shift_cont h) continuous_id
  have hn : E.Nonempty := by
    let y := fun d : D ↦ if d = 0 then (1 : ZMod 2) else 0
    refine ⟨y,?_⟩
    intro he
    have ht : y (h+0) = y 0 := congrFun he 0
    simp [y,h_ne] at ht
  intro he
  have hz : ν E = 0 := ae_iff.mp he
  exact (ho.measure_pos ν hn).ne' hz

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeRandomAction -/

/-! # Random homomorphism skew shift of a direct sum of Prüfer groups -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

abbrev X := Ω × Y

def α (g : GroupSum) (z : X) : X := (z.1,bernoulli.act (ψ z.1 g) z.2)

theorem α_meas (g : GroupSum) : Measurable (α g) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro d
  let e : D → Y → ZMod 2 := fun b y ↦ y (b+d)
  have he : Measurable (Function.uncurry e) := measurable_from_prod_countable_right
    (fun b ↦ measurable_pi_apply (b+d))
  exact he.comp (((ψ_meas g).comp measurable_fst).prodMk measurable_snd)

theorem α_preserves (g : GroupSum) : MeasurePreserving (α g) (ρ.prod ν) (ρ.prod ν) := by
  refine ⟨α_meas g,?_⟩
  ext A hA
  rw [Measure.map_apply (α_meas g) hA,Measure.prod_apply ((α_meas g) hA),Measure.prod_apply hA]
  exact lintegral_congr_ae (Eventually.of_forall fun ω ↦
    (bernoulli.preserves (ψ ω g)).measure_preimage (measurable_prodMk_left hA).nullMeasurableSet)

def action : Mixing.System GroupSum X where
  measure := ρ.prod ν
  probability := inferInstance
  act := α
  act_one := by funext z; simp [α,bernoulli.act_one]
  act_mul := by intro g k; funext z; simp [α,bernoulli.act_mul]
  preserves := α_preserves

theorem split_action (d : Shift) (z : X) :
    action.act (split d) z = (z.1,bernoulli.act d z.2) := by
  change α _ _ = _
  rw [α,split_ψ]

def R : X ≃ᵐ X where
  toFun := action.act (split (Multiplicative.ofAdd h))
  invFun := action.act (split (Multiplicative.ofAdd h))
  left_inv := by
    intro z
    let d := Multiplicative.ofAdd h
    change (action.act (split d) ∘ action.act (split d)) z = z
    rw [← action.act_mul,← map_mul,show d*d=1 from Multiplicative.toAdd.injective twice_h,
      map_one,action.act_one]
    rfl
  right_inv := by
    intro z
    let d := Multiplicative.ofAdd h
    change (action.act (split d) ∘ action.act (split d)) z = z
    rw [← action.act_mul,← map_mul,show d*d=1 from Multiplicative.toAdd.injective twice_h,
      map_one,action.act_one]
    rfl
  measurable_toFun := (action.preserves _).measurable
  measurable_invFun := (action.preserves _).measurable

theorem R_preserves : MeasurePreserving R action.measure action.measure := action.preserves _

theorem R_involution : Function.Involutive R := R.left_inv

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeImpulse -/

/-! # Transpositions in remote coordinates of the parameter -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

def swaps (j : ℕ) (z : X) : X := (twist j 1 + z.1,z.2)

theorem swaps_preserves (j : ℕ) : MeasurePreserving (swaps j) action.measure action.measure :=
  (measurePreserving_add_left ρ _).prod (MeasurePreserving.id ν)

def fields : Set (Set X) :=
  {A | MeasurableSet A ∧ ∀ᶠ j in atTop, swaps j ⁻¹' A = A}

theorem fields_pi : IsPiSystem fields := by
  rintro A ⟨hA,h⟩ B ⟨hB,k⟩ _
  refine ⟨hA.inter hB,?_⟩
  filter_upwards [h,k] with j hj hk
  rw [preimage_inter,hj,hk]

theorem fields_univ : univ ∈ fields :=
  ⟨MeasurableSet.univ,Eventually.of_forall fun _ ↦ preimage_univ⟩

theorem fields_gen : (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom fields := by
  apply le_antisymm
  swap
  · apply MeasurableSpace.generateFrom_le
    exact fun _ h ↦ h.1
  let ambient := (inferInstance : MeasurableSpace X)
  let m := MeasurableSpace.generateFrom fields
  have hc (v : Tail) : @Measurable _ _ m _ (fun z : X ↦ z.1.val v) := by
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨((measurable_pi_apply v).comp (measurable_subtype_coe.comp measurable_fst)) hA,?_⟩
    have he := v.support.finite_toSet.compl_mem_cofinite
    rw [Nat.cofinite_eq_atTop] at he
    filter_upwards [he] with j hj
    ext z
    change (1 : ℕ) • v j + z.1.val v ∈ A ↔ z.1.val v ∈ A
    rw [Finsupp.notMem_support_iff.mp hj,smul_zero,zero_add]
  have hf : @Measurable _ _ m _ (Prod.fst : X → Ω) :=
    (@Measurable.of_eval _ _ _ m _ _ hc).subtype_mk
  have hs : @Measurable _ _ m _ (Prod.snd : X → Y) := by
    intro B hB
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨measurable_snd hB,Eventually.of_forall fun _ ↦ rfl⟩
  have hid : @Measurable _ _ m ambient (id : X → X) := hf.prodMk hs
  simpa only [measurable_iff_comap_le,MeasurableSpace.comap_id] using hid

def impulse (j : ℕ) : GroupSum := Multiplicative.ofAdd (0,Finsupp.single j h)

theorem impulse_escapes : Tendsto impulse atTop cofinite := by
  have hi : Function.Injective impulse := by
    intro i j he
    have heq : Finsupp.single i h = Finsupp.single j h := congrArg (fun g : GroupSum ↦ g.toAdd.2) he
    by_contra hne
    have ht := congrArg (fun v : Tail ↦ v i) heq
    simp [h_ne,Ne.symm hne] at ht
  rw [← Nat.cofinite_eq_atTop]
  exact hi.tendsto_cofinite

theorem impulse_choice (j : ℕ) (z : X) :
    α (impulse j) z = z ∨ α (impulse j) z = R z := by
  have ht : impulse j * impulse j = 1 := by
    apply Multiplicative.toAdd.injective
    change (0,Finsupp.single j h) + (0,Finsupp.single j h) = ((0,0) : D × Tail)
    simp [← Finsupp.single_add,twice_h]
  have he : (2 : ℕ) • (ψ z.1 (impulse j)).toAdd = 0 := by
    rw [two_nsmul]
    change Multiplicative.toAdd (ψ z.1 (impulse j) * ψ z.1 (impulse j)) = 0
    rw [← map_mul,ht,map_one]
    rfl
  have hr : R z = (z.1,bernoulli.act invol z.2) := split_action invol z
  rw [hr,α]
  rcases order_two he with h₁|h₂
  · rw [show ψ z.1 (impulse j) = 1 from Multiplicative.toAdd.injective h₁,bernoulli.act_one]
    exact Or.inl rfl
  · rw [show ψ z.1 (impulse j) = invol from Multiplicative.toAdd.injective h₂]
    exact Or.inr rfl

theorem swaps_impulse (j : ℕ) (z : X) :
    α (impulse j) (swaps j z) = swaps j (R (α (impulse j) z)) := by
  have he : ψ (twist j 1 + z.1) (impulse j) = invol * ψ z.1 (impulse j) := by
    apply Multiplicative.toAdd.injective
    rw [ψ_twist,one_smul]
    change _ + Finsupp.single j h j = h + _
    rw [Finsupp.single_eq_same,add_comm]
  rw [show R (α (impulse j) z) = _ from split_action invol (α (impulse j) z)]
  simp only [swaps,α,he,bernoulli.act_mul,Function.comp_apply]

theorem R_nontrivial : ¬ action.act (split invol) =ᵐ[action.measure] id := by
  intro hR
  apply shift_nontrivial
  have hp : MeasurePreserving Prod.snd action.measure ν := measurePreserving_snd
  rw [← hp.map_eq]
  apply (ae_map_iff hp.measurable.aemeasurable
    (measurableSet_eq_fun (bernoulli.preserves _).measurable measurable_id)).mpr
  filter_upwards [hR] with z hz
  rw [split_action] at hz
  exact congrArg Prod.snd hz

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeBinary -/

/-! # A genuinely binary limit in the escaping closure -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

set_option maxHeartbeats 500000 in
private theorem pair_identity {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (j : ℕ) (h₁ : swaps j ⁻¹' A = A) (h₂ : swaps j ⁻¹' B = B) :
    action.measure.real (A ∩ α (impulse j) ⁻¹' B) =
      (2 : ℝ)⁻¹ * action.measure.real (A ∩ B) +
      (2 : ℝ)⁻¹ * action.measure.real (A ∩ R ⁻¹' B) := by
  let μ := action.measure
  let C := A ∩ α (impulse j) ⁻¹' B
  let D := A ∩ α (impulse j) ⁻¹' (R ⁻¹' B)
  have hc : MeasurableSet C := hA.inter (α_meas _ hB)
  have hd : MeasurableSet D := hA.inter (α_meas _ (R.measurable hB))
  have he : swaps j ⁻¹' C = D := by
    unfold C
    rw [preimage_inter,h₁]
    congr 1
    ext z
    change α (impulse j) (swaps j z) ∈ B ↔ _
    rw [swaps_impulse]
    change R (α (impulse j) z) ∈ swaps j ⁻¹' B ↔ _
    rw [h₂]
    rfl
  have heq : μ.real D = μ.real C := by
    rw [← he]
    exact (swaps_preserves j).measureReal_preimage hc.nullMeasurableSet
  let f := fun E : Set X ↦ E.indicator (fun _ ↦ (1 : ℝ))
  have hi (E : Set X) (h : MeasurableSet E) : Integrable (f E) μ :=
    (integrable_const _).indicator h
  have hv (E : Set X) (h : MeasurableSet E) : ∫ x, f E x ∂μ = μ.real E := by
    unfold f
    rw [integral_indicator h,setIntegral_const]
    simp
  have hu : (∫ x, f C x + f D x ∂μ) = ∫ x, f (A ∩ B) x + f (A ∩ R ⁻¹' B) x ∂μ := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    change f C z + f D z = _
    simp only [f,C,D,Set.indicator,mem_inter_iff,mem_preimage]
    rcases impulse_choice j z with e|e
    · rw [e]
    · rw [e,R_involution z,add_comm]
  rw [integral_add (hi _ hc) (hi _ hd),integral_add (hi _ (hA.inter hB))
    (hi _ (hA.inter (R.measurable hB))),hv _ hc,hv _ hd,hv _ (hA.inter hB),
    hv _ (hA.inter (R.measurable hB)),heq] at hu
  change μ.real C = (2 : ℝ)⁻¹ * μ.real (A ∩ B) + (2 : ℝ)⁻¹ * μ.real (A ∩ R ⁻¹' B)
  linarith

def pair : Bool → X ≃ᵐ X := fun i ↦ if i then R else MeasurableEquiv.refl X

theorem pair_preserves (i : Bool) : MeasurePreserving (pair i) action.measure action.measure := by
  cases i
  · exact MeasurePreserving.id _
  · exact R_preserves

theorem binary_combination_at {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ atTop) :
    FiniteRectangleLimit action (q.map impulse)
      (fun _ : Bool ↦ (2 : ℝ)⁻¹) (fun i ↦ pair i) := by
  apply finiteRectangleLimit_of_pi action fields fields_pi fields_gen fields_univ
    (q.map impulse) _ pair pair_preserves
  rintro A ⟨hA,ha⟩ B ⟨hB,hb⟩
  apply EventuallyEq.tendsto
  rw [Ultrafilter.coe_map,EventuallyEq,eventually_map]
  filter_upwards [ha.filter_mono hq,hb.filter_mono hq] with j h₁ h₂
  rw [Fintype.sum_bool,add_comm]
  exact pair_identity hA hB j h₁ h₂

theorem binary_combination :
    ∃ p ∈ freeUltrafilters GroupSum, FiniteRectangleLimit action p
      (fun _ : Bool ↦ (2 : ℝ)⁻¹) (fun i ↦ pair i) := by
  obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  refine ⟨q.map impulse,?_,?_⟩
  · change (q.map impulse : Filter GroupSum) ≤ cofinite
    rw [Ultrafilter.coe_map]
    exact impulse_escapes.mono_left hq
  exact binary_combination_at hq

theorem binary_wot (f g : Lp ℂ 2 action.measure) :
    Tendsto (fun j ↦ inner ℂ f (action.koopmanRep (impulse j) g)) atTop
      (𝓝 (inner ℂ f ((2 : ℝ)⁻¹ • g + (2 : ℝ)⁻¹ • Lp.compMeasurePreserving R R_preserves g))) := by
  rw [tendsto_iff_ultrafilter]
  intro q hq
  have ht := tendsto_ultrafilterOperator_coeff action.koopmanRep (q.map impulse) f g
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff,
    (binary_combination_at hq).operator pair_preserves g,Fintype.sum_bool,add_comm] at ht
  change Tendsto _ _ (𝓝 (inner ℂ f
    ((2 : ℝ)⁻¹ • Lp.compMeasurePreserving id (MeasurePreserving.id _) g +
    (2 : ℝ)⁻¹ • Lp.compMeasurePreserving R R_preserves g))) at ht
  rw [Lp.compMeasurePreserving_id_apply] at ht
  exact ht

theorem binary_limit : ∃ p ∈ freeUltrafilters GroupSum,
    ∀ f, ultrafilterOperator action.koopmanRep p f =
      (2 : ℝ)⁻¹ • f + (2 : ℝ)⁻¹ • Lp.compMeasurePreserving R R_preserves f := by
  obtain ⟨p,hp,h⟩ := binary_combination
  refine ⟨p,hp,fun f ↦ ?_⟩
  rw [h.operator pair_preserves f,Fintype.sum_bool,add_comm]
  change (2 : ℝ)⁻¹ • Lp.compMeasurePreserving id (MeasurePreserving.id _) f + _ = _
  rw [Lp.compMeasurePreserving_id_apply]
  rfl

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeSplit -/

/-! # Divisible split kernels in finite extensions

This step of the no-finite-extension example permits the splitting
homomorphism to depend on the parameter. No bound on the fiber size is used.
-/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G D X Y : Type*} [CommGroup G] [Group D]

/-- Divisibility descends to the kernel of a split epimorphism. -/
theorem split_kernel_divisible (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (ψ : G →* D) (s : D →* G) (hs : Function.RightInverse s ψ)
    {g : G} (hg : ψ g = 1) (n : ℕ) (hn : 0 < n) :
    ∃ a : G, ψ a = 1 ∧ a ^ n = g := by
  obtain ⟨a,ha⟩ := hdiv g n hn
  refine ⟨a * (s (ψ a))⁻¹, ?_, ?_⟩
  · rw [map_mul, map_inv, hs (ψ a), mul_inv_cancel]
  · rw [mul_pow, inv_pow, ← map_pow, ← map_pow, ha, hg, map_one, inv_one, mul_one]

variable [MeasurableSpace X] {T : Mixing.System G X}

/-- A divisible kernel acts trivially on every finite invariant set. -/
theorem finite_action_split_kernel (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (ψ : G →* D) (s : D →* G) (hs : Function.RightInverse s ψ)
    (A : Set X) (hA : A.Finite) (hact : ∀ g : G, ψ g = 1 → MapsTo (T.act g) A A)
    (g : G) (hg : ψ g = 1) (x : X) (hx : x ∈ A) :
    T.act g x = x := by
  let _ := hA.to_subtype
  let n := Nat.card (Equiv.Perm A)
  have hn : 0 < n := Nat.card_pos
  obtain ⟨a,ha,hpow⟩ := split_kernel_divisible hdiv ψ s hs hg n hn
  have hi : ψ a⁻¹ = 1 := by rw [map_inv, ha, inv_one]
  let e : Equiv.Perm A :=
    { toFun := fun z ↦ ⟨T.act a z, hact a ha z.property⟩
      invFun := fun z ↦ ⟨T.act a⁻¹ z, hact a⁻¹ hi z.property⟩
      left_inv := fun z ↦ Subtype.ext (by
        change (T.act a⁻¹ ∘ T.act a) z.val = z.val
        rw [← T.act_mul, inv_mul_cancel, T.act_one]
        rfl)
      right_inv := fun z ↦ Subtype.ext (by
        change (T.act a ∘ T.act a⁻¹) z.val = z.val
        rw [← T.act_mul, mul_inv_cancel, T.act_one]
        rfl) }
  have hp (k : ℕ) : T.act (a ^ k) x = ((e ^ k) ⟨x,hx⟩).val := by
    induction k with
    | zero => simp [T.act_one]
    | succ k ih =>
      rw [pow_succ', T.act_mul, Function.comp_apply, ih, pow_succ']
      rfl
  rw [← hpow, hp, show e ^ n = 1 from pow_card_eq_one']
  rfl

variable [Countable G] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    {U : Mixing.System G Y}

/-- For almost every base point the extension acts on its conditional support
through the prescribed summand. The statement is simultaneous in all group elements. -/
theorem finite_extension_factors_through_split_kernel (F : FactorMap T U)
    (hfinite : ∀ᵐ y ∂U.measure, ∃ A : Finset X, ∀ᵐ x ∂F.conditionalKernel y, x ∈ A)
    (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (ψ : Y → G →* D) (s : D →* G)
    (hs : ∀ y, Function.RightInverse s (ψ y))
    (hbase : ∀ᵐ y ∂U.measure, ∀ g, ψ y g = 1 → U.act g y = y) :
    ∀ᵐ y ∂U.measure, ∀ᵐ x ∂F.conditionalKernel y, ∀ g : G,
      T.act g x = T.act (s (ψ y g)) x := by
  filter_upwards [hfinite, hbase, ae_all_iff.mpr F.ae_conditionalKernel_equivariant]
    with y hy hfix heq
  obtain ⟨A,hA⟩ := hy
  let κ := F.conditionalKernel y
  let B := {x | 0 < κ {x}}
  have hB : B.Finite := A.finite_toSet.subset (fun _ hx ↦ degree_atom_property hx hA)
  have hact (g : G) (hg : ψ y g = 1) : MapsTo (T.act g) B B := by
    intro x hx
    have he : κ.map (T.act g) = κ := by simpa only [κ, hfix _ hg] using heq g
    change 0 < κ {T.act g x}
    rw [← he, Measure.map_apply (T.preserves g).measurable (measurableSet_singleton _)]
    exact lt_of_lt_of_le (show 0 < κ {x} from hx)
      (measure_mono (singleton_subset_iff.mpr rfl))
  filter_upwards [degree_pos_of_ae_finset hA] with x hx
  intro g
  have he := finite_action_split_kernel (T := T) hdiv (ψ y) s (hs y) B hB hact
    ((s (ψ y g))⁻¹ * g) (by rw [map_mul, map_inv, hs y _, inv_mul_cancel]) x hx
  have ha := congrArg (T.act (s (ψ y g))) he
  change (T.act (s (ψ y g)) ∘ T.act ((s (ψ y g))⁻¹ * g)) x = _ at ha
  rwa [← T.act_mul, mul_inv_cancel_left] at ha

end LightMixing
end

/-! ## LightMixing.DegreeFibreModel -/

/-! # Pointwise finite fibres, products and conditional atoms -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    {T : Mixing.System G X} {U : Mixing.System G Y}

/-- Finite fibres after discarding one null set from the extension. -/
def FiniteFibreModel (μ : Measure X) (π : X → Y) : Prop :=
  ∃ C : Set X, (∀ᵐ x ∂μ, x ∈ C) ∧ ∀ y, (C ∩ π ⁻¹' {y}).Finite

omit [MeasurableSpace Y] in
theorem FiniteFibreModel.square {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → Y} (h : FiniteFibreModel μ π) :
    FiniteFibreModel (μ.prod μ) (Prod.map π π) := by
  obtain ⟨C,hC,hs⟩ := h
  refine ⟨C ×ˢ C,?_,?_⟩
  · filter_upwards [(measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hC,
      (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hC] with z hz hw
    exact ⟨hz,hw⟩
  intro y
  apply ((hs y.1).prod (hs y.2)).subset
  rintro z ⟨hz,he⟩
  change (π z.1, π z.2) = y at he
  exact ⟨⟨hz.1,congrArg Prod.fst he⟩,hz.2,congrArg Prod.snd he⟩

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y] (F : FactorMap T U)

theorem finite_conditional_of_model (h : FiniteFibreModel T.measure F.toFun) :
    ∀ᵐ y ∂U.measure, ∃ D : Finset X, ∀ᵐ x ∂F.conditionalKernel y, x ∈ D := by
  obtain ⟨C,hC,hf⟩ := h
  rw [← F.comp_conditionalKernel] at hC
  filter_upwards [F.ae_conditionalKernel_fibre,Measure.ae_ae_of_ae_comp hC] with y hy hx
  refine ⟨(hf y).toFinset,?_⟩
  filter_upwards [hy,hx] with x h₁ h₂
  exact (hf y).mem_toFinset.mpr ⟨h₂,h₁⟩

theorem finite_extension_seen_atom
    (h : ∀ᵐ y ∂U.measure, ∃ D : Finset X, ∀ᵐ x ∂F.conditionalKernel y, x ∈ D) :
    ∀ᵐ x ∂T.measure, 0 < F.conditionalKernel (F.toFun x) {x} := by
  have hm : MeasurableSet {x | 0 < F.conditionalKernel (F.toFun x) {x}} :=
    measurableSet_lt measurable_const (degree_measurable_atom _ F.preserves.measurable _)
  rw [← F.comp_conditionalKernel]
  apply (Measure.ae_comp_iff hm).mpr
  filter_upwards [h,F.ae_conditionalKernel_fibre] with y hy hf
  obtain ⟨D,hD⟩ := hy
  filter_upwards [degree_pos_of_ae_finset hD,hf] with x hx he
  rwa [he]

theorem finite_model_of_conditional
    (h : ∀ᵐ y ∂U.measure, ∃ D : Finset X, ∀ᵐ x ∂F.conditionalKernel y, x ∈ D) :
    FiniteFibreModel T.measure F.toFun := by
  let C := {x | 0 < F.conditionalKernel (F.toFun x) {x} ∧
    ∃ D : Finset X, ∀ᵐ z ∂F.conditionalKernel (F.toFun x), z ∈ D}
  refine ⟨C,(finite_extension_seen_atom F h).and (F.preserves.quasiMeasurePreserving.ae h),?_⟩
  intro y
  by_cases he : (C ∩ F.toFun ⁻¹' {y}).Nonempty
  · obtain ⟨x,hx,hy⟩ := he
    obtain ⟨D,hD⟩ := hx.2
    rw [show F.toFun x = y from hy] at hD
    apply D.finite_toSet.subset
    rintro z ⟨hz,he⟩
    exact degree_atom_property (by rw [← show F.toFun z = y from he]; exact hz.1) hD
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact finite_empty

end LightMixing
end
end

/-! ## LightMixing.DegreeJoiningAC -/

/-! # A joining over the product of the base measures is absolutely
continuous when the conditional fibres are finite -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    {T : Mixing.System G X} {U : Mixing.System G Y} {q : Measure (X × X)}

theorem finite_extension_joining_ac (F : FactorMap T U)
    (hf : FiniteFibreModel T.measure F.toFun)
    (hq : IsJoining T T q)
    (hproj : MeasurePreserving (Prod.map F.toFun F.toFun) q (U.measure.prod U.measure)) :
    q ≪ T.measure.prod T.measure := by
  let κ := F.conditionalKernel
  have he : (κ ∥ₖ κ) ∘ₘ (U.measure.prod U.measure) = T.measure.prod T.measure := by
    rw [← F.comp_conditionalKernel,Measure.prod_comp_right,Measure.prod_comp_left,
      Measure.comp_assoc, Kernel.parallelComp_comp_parallelComp,Kernel.id_comp,Kernel.comp_id]
  have hatom := finite_extension_seen_atom F (finite_conditional_of_model F hf)
  intro A hA
  have hnull : ∀ᵐ z ∂(κ ∥ₖ κ) ∘ₘ (U.measure.prod U.measure), z ∉ A := by
    rw [he]
    exact measure_eq_zero_iff_ae_notMem.mp hA
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hproj.quasiMeasurePreserving.ae (Measure.ae_ae_of_ae_comp hnull),
    hq.fst.quasiMeasurePreserving.ae hatom,hq.snd.quasiMeasurePreserving.ae hatom]
      with z hz h₁ h₂ hmem
  have hzero := measure_eq_zero_iff_ae_notMem.mpr hz
  rw [Kernel.parallelComp_apply] at hzero
  have hle : (κ (F.toFun z.1)).prod (κ (F.toFun z.2)) ({z.1} ×ˢ {z.2}) = 0 := by
    apply measure_mono_null _ hzero
    rintro w ⟨hw₁,hw₂⟩
    rwa [show w = z from Prod.ext hw₁ hw₂]
  rw [Measure.prod_prod] at hle
  exact mul_ne_zero h₁.ne' h₂.ne' hle

end LightMixing
end
end

/-! ## LightMixing.DegreeFiniteGap -/

/-! # An invariant observable on a finite extension of an ergodic action
has a gap above zero -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    {T : Mixing.System G X} {U : Mixing.System G Y} (F : FactorMap T U)

omit [MeasurableEq Y] in
/-- The conditional probabilities of each invariant event are almost surely
constant over an ergodic factor. -/
theorem conditional_const (he : U.IsErgodic) {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ g, T.act g ⁻¹' A = A) :
    ∃ c : ℝ≥0∞, ∀ᵐ y ∂U.measure, F.conditionalKernel y A = c := by
  apply Mixing.System.ae_eq_const_of_invariance he (F.conditionalKernel.measurable_coe hA)
  intro g
  filter_upwards [F.ae_conditionalKernel_equivariant g] with y hy
  change F.conditionalKernel (U.act g y) A = _
  rw [← hy,Measure.map_apply (T.preserves g).measurable hA,hinv]

/-- Each shrinking event of positive values has a constant conditional mass.
A single finite fibre misses at least one event, forcing its total mass to vanish. -/
theorem finite_extension_gap (hf : FiniteFibreModel T.measure F.toFun) (he : U.IsErgodic)
    (d : X → ℝ) (hd : Measurable d) (hinv : ∀ g x, d (T.act g x) = d x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂T.measure, d x < δ → d x ≤ 0 := by
  let u := fun n : ℕ ↦ 1 / ((n : ℝ)+1)
  let A := fun n : ℕ ↦ {x | 0 < d x ∧ d x < u n}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_lt measurable_const hd).inter (measurableSet_lt hd measurable_const)
  have hi (n : ℕ) (g : G) : T.act g ⁻¹' A n = A n := by ext; simp [A,hinv]
  choose c hc using fun n ↦ conditional_const F he (hm n) (hi n)
  obtain ⟨y,⟨D,hD⟩,hy⟩ := ((finite_conditional_of_model F hf).and (ae_all_iff.mpr hc)).exists
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h (x : X) : ∀ᶠ n in atTop, x ∉ A n := by
    by_cases hx : 0 < d x
    · filter_upwards [ht.eventually_lt_const hx] with n hn
      exact fun e ↦ hn.not_gt e.2
    · exact Eventually.of_forall fun _ e ↦ hx e.1
  obtain ⟨n,hn⟩ := (D.finite_toSet.eventually_all.mpr fun x _ ↦ h x).exists
  have hz : c n = 0 := by
    rw [← hy n]
    exact measure_eq_zero_iff_ae_notMem.mpr (hD.mono fun x hx ↦ hn x hx)
  have hnull : ∀ᵐ x ∂T.measure, x ∉ A n := by
    rw [← F.comp_conditionalKernel]
    apply (Measure.ae_comp_iff (hm n).compl).mpr
    filter_upwards [hc n] with z hz'
    exact measure_eq_zero_iff_ae_notMem.mp (hz'.trans hz)
  refine ⟨u n,by unfold u; positivity,?_⟩
  filter_upwards [hnull] with x hx hlt
  exact le_of_not_gt fun hp ↦ hx ⟨hp,hlt⟩

end LightMixing
end
end

/-! ## LightMixing.DegreeRows -/

/-! # Row classes of an invariant event on the product -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory symmDiff

namespace LightMixing.Rows

variable {G X : Type*} [Group G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {A : Set (X × X)}

def sectionAt (A : Set (X × X)) (x : X) : Set X := Prod.mk x ⁻¹' A

def distance (μ : Measure X) (A : Set (X × X)) (z : X × X) : ℝ :=
  μ.real (sectionAt A z.1 ∆ sectionAt A z.2)

def classes (μ : Measure X) (A : Set (X × X)) (x : X) : Set X :=
  {y | sectionAt A x =ᵐ[μ] sectionAt A y}

theorem measurable_distance (hA : MeasurableSet A) : Measurable (distance μ A) := by
  let L := fun z : (X × X) × X ↦ (z.1.1,z.2)
  let R := fun z : (X × X) × X ↦ (z.1.2,z.2)
  have hl : Measurable L := measurable_fst.fst.prodMk measurable_snd
  have hr : Measurable R := measurable_fst.snd.prodMk measurable_snd
  exact (measurable_measure_prodMk_left (ν := μ) ((hl hA).symmDiff (hr hA))).ennreal_toReal

theorem class_iff (x y : X) : y ∈ classes μ A x ↔ distance μ A (x,y) = 0 :=
  (measure_symmDiff_eq_zero_iff.symm.trans (measureReal_eq_zero_iff (measure_ne_top _ _)).symm)

theorem class_measurable (hA : MeasurableSet A) (x : X) : MeasurableSet (classes μ A x) := by
  rw [show classes μ A x = (fun y ↦ distance μ A (x,y)) ⁻¹' {0} by
    ext y; exact class_iff _ _]
  exact ((measurable_distance hA).comp measurable_prodMk_left) (measurableSet_singleton _)

/-- Almost every row has a set of positive mass of identical rows, once
the pairwise distance has a gap directly above zero. -/
theorem class_pos [StandardBorelSpace X] (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ z ∂μ.prod μ, distance μ A z < δ → distance μ A z ≤ 0) :
    ∀ᵐ x ∂μ, 0 < μ (classes μ A x) := by
  obtain ⟨𝒜,hcount,hd⟩ := exists_countable_measureDense μ
  let _ := hcount.to_subtype
  let C := fun s : 𝒜 ↦ {x | μ.real (sectionAt A x ∆ s.val) < δ / 2}
  have hp (s : 𝒜) : ∀ᵐ x ∂μ, x ∈ C s → 0 < μ (C s) := by
    by_cases h : μ (C s) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx hy
      exact (hx hy).elim
    · exact Eventually.of_forall fun _ _ ↦ pos_iff_ne_zero.mpr h
  filter_upwards [Measure.ae_ae_of_ae_prod h,ae_all_iff.mpr hp] with x hx hp'
  obtain ⟨s,hs,hsmall⟩ := hd.approx (sectionAt A x) (measurable_prodMk_left hA)
    (measure_ne_top _ _) (δ / 2) (by positivity)
  have hxs : μ.real (sectionAt A x ∆ s) < δ / 2 := by
    have ht := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hsmall
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 2)] at ht
  apply (hp' ⟨s,hs⟩ hxs).trans_le
  apply measure_mono_ae
  filter_upwards [hx] with y hy hys
  change μ.real (sectionAt A y ∆ s) < δ / 2 at hys
  rw [symmDiff_comm] at hys
  rw [class_iff]
  apply le_antisymm _ measureReal_nonneg
  apply hy
  apply (measureReal_symmDiff_le (t := s) _).trans_lt
  linarith

variable {T : Mixing.System G X}

theorem distance_invariant (hA : MeasurableSet A)
    (ha : ∀ g, T.prodAct T g ⁻¹' A = A) (g : G) (z : X × X) :
    distance T.measure A (T.prodAct T g z) = distance T.measure A z := by
  have he (x : X) : T.act g ⁻¹' (sectionAt A (T.act g x)) = sectionAt A x := by
    ext y
    change (x,y) ∈ T.prodAct T g ⁻¹' A ↔ _
    rw [ha]
    rfl
  change T.measure.real (sectionAt A (T.act g z.1) ∆ sectionAt A (T.act g z.2)) = _
  have hm (x : X) : MeasurableSet (sectionAt A x) := measurable_prodMk_left hA
  rw [← (T.preserves g).measureReal_preimage ((hm _).symmDiff (hm _)).nullMeasurableSet,
    preimage_symmDiff,he,he]
  rfl

end LightMixing.Rows
end
end

/-! ## LightMixing.DegreeSeparate -/

/-! # Separate invariance of product events for finite extensions -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory symmDiff

namespace LightMixing.Rows

variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    {T : Mixing.System G X} {U : Mixing.System G Y} {A : Set (X × X)}

theorem class_orbit_finite (hA : MeasurableSet A)
    (ha : ∀ g, T.prodAct T g ⁻¹' A = A) (x : X)
    (hx : 0 < T.measure (classes T.measure A x)) :
    (range fun g ↦ classes T.measure A (T.act g x)).Finite := by
  let C := classes T.measure A
  let I := range fun g ↦ C (T.act g x)
  have hm (i : I) : MeasurableSet i.val := by
    obtain ⟨g,hg⟩ := i.property
    rw [← hg]
    exact class_measurable hA _
  have he (i : I) : T.measure i.val = T.measure (C x) := by
    obtain ⟨g,hg⟩ := i.property
    rw [← (T.preserves g).measure_preimage (hm i).nullMeasurableSet,← hg]
    congr 1
    ext y
    change T.act g y ∈ classes T.measure A (T.act g x) ↔ _
    rw [class_iff,class_iff]
    exact congrArg (· = (0 : ℝ)) (distance_invariant hA ha g (x,y)) |>.to_iff
  have hd : Pairwise (fun i j : I ↦ Disjoint i.val j.val) := by
    intro i j hne
    apply Set.disjoint_left.mpr
    intro z hi hj
    apply hne
    apply Subtype.ext
    obtain ⟨g,hg⟩ := i.property
    obtain ⟨k,hk⟩ := j.property
    rw [← hg] at hi ⊢
    rw [← hk] at hj ⊢
    have hi' : sectionAt A (T.act g x) =ᵐ[T.measure] sectionAt A z := hi
    have hj' : sectionAt A (T.act k x) =ᵐ[T.measure] sectionAt A z := hj
    ext y
    exact ⟨fun hy ↦ (hj'.trans hi'.symm).trans hy,
      fun hy ↦ (hi'.trans hj'.symm).trans hy⟩
  by_contra hf
  let f : ℕ ↪ I := Set.Infinite.natEmbedding I hf
  have hdis : Pairwise (fun i j ↦ Disjoint (f i).val (f j).val) :=
    fun _ _ h ↦ hd (f.injective.ne h)
  have hbad := measure_iUnion (μ := T.measure) hdis (fun i ↦ hm (f i))
  rw [show (fun i ↦ T.measure (f i).val) = fun _ ↦ T.measure (C x) from
    funext fun i ↦ he (f i),ENNReal.tsum_const_eq_top_of_ne_zero hx.ne'] at hbad
  exact measure_ne_top _ _ hbad

theorem class_fixed (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (hA : MeasurableSet A) (ha : ∀ g, T.prodAct T g ⁻¹' A = A) (x : X)
    (hx : 0 < T.measure (classes T.measure A x)) (g : G) :
    sectionAt A (T.act g x) =ᵐ[T.measure] sectionAt A x := by
  let C := classes T.measure A
  let I := range fun g ↦ C (T.act g x)
  let _ : Finite I := (class_orbit_finite hA ha x hx).to_subtype
  let R := fun (g : G) (D : Set X) ↦ T.act g ⁻¹' D
  have hep (g : G) (y : X) : R g (C y) = C (T.act g⁻¹ y) := by
    ext z
    change T.act g z ∈ classes T.measure A y ↔ _
    have h := distance_invariant hA ha g (T.act g⁻¹ y,z)
    change distance T.measure A (T.act g (T.act g⁻¹ y), T.act g z) = _ at h
    rw [show T.act g (T.act g⁻¹ y) = y by
      change (T.act g ∘ T.act g⁻¹) y = _
      rw [← T.act_mul,mul_inv_cancel,T.act_one]; rfl] at h
    rw [class_iff,class_iff,h]
  have hmem (g : G) : MapsTo (R g) I I := by
    rintro _ ⟨h,rfl⟩
    exact ⟨g⁻¹ * h,by simp only [hep,T.act_mul,Function.comp_apply]⟩
  let e : G →* Equiv.Perm I :=
    { toFun := fun g ↦
        { toFun := fun i ↦ ⟨R g i.val,hmem g i.property⟩
          invFun := fun i ↦ ⟨R g⁻¹ i.val,hmem _ i.property⟩
          left_inv := fun i ↦ Subtype.ext (by
            change R g⁻¹ (R g i.val) = i.val
            simp [R,← preimage_comp,← T.act_mul,T.act_one])
          right_inv := fun i ↦ Subtype.ext (by
            change R g (R g⁻¹ i.val) = i.val
            simp [R,← preimage_comp,← T.act_mul,T.act_one]) }
      map_one' := by
        apply Equiv.ext
        intro i
        exact Subtype.ext (show R 1 i.val = i.val by simp [R,T.act_one])
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro i
        exact Subtype.ext (show R (a*b) i.val = R a (R b i.val) by
          rw [mul_comm]; simp [R,T.act_mul,preimage_comp]) }
  obtain ⟨a,ha'⟩ := hdiv g⁻¹ (Nat.card (Equiv.Perm I)) Nat.card_pos
  have he : e g⁻¹ = 1 := by rw [← ha',map_pow,pow_card_eq_one']
  let i : I := ⟨C x,1,by simp [T.act_one]⟩
  have heq : R g⁻¹ (C x) = C x := congrArg (fun f : Equiv.Perm I ↦ (f i).val) he
  rw [hep,inv_inv] at heq
  change x ∈ C (T.act g x)
  rw [heq]
  exact (show sectionAt A x =ᵐ[T.measure] sectionAt A x from EventuallyEq.rfl)

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]

/-- A divisible abelian action with finite fibres over a weakly mixing base
has no nontrivial finite-dimensional motion. Here this is expressed directly
as separate invariance of sets fixed by the diagonal action. -/
theorem separate (F : FactorMap T U) (hf : FiniteFibreModel T.measure F.toFun)
    (he : (U.prod U).IsErgodic) (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (hA : MeasurableSet A) (ha : ∀ g, T.prodAct T g ⁻¹' A = A) (g : G) :
    Prod.map (T.act g) id ⁻¹' A =ᵐ[T.measure.prod T.measure] A := by
  obtain ⟨δ,hδ,h⟩ := finite_extension_gap (F.prod F) hf.square he _ (measurable_distance hA)
    (distance_invariant hA ha)
  rw [eventuallyEqSet_iff]
  have hm : MeasurableSet {z : X × X | z ∈ Prod.map (T.act g) id ⁻¹' A ↔ z ∈ A} := by
    have hm' := ((T.preserves g).measurable.prodMap measurable_id) hA
    rw [show {z : X × X | z ∈ Prod.map (T.act g) id ⁻¹' A ↔ z ∈ A} =
        ((Prod.map (T.act g) id ⁻¹' A) ∆ A)ᶜ by ext; simp]
    exact (hm'.symmDiff hA).compl
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [class_pos hA hδ h] with x hx
  exact eventuallyEqSet_iff.mp (class_fixed hdiv hA ha x hx g)

end LightMixing.Rows
end
end

/-! ## LightMixing.ExamplesFlowSingular -/

/-! # Pairwise singular translates in the flow criterion -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory Filter Set
open scoped ENNReal

variable {G X : Type*} [Group G] [MeasurableSpace X]

/-- Two different ergodic laws for the same action have disjoint supports
modulo null sets. We use invariant Radon--Nikodym derivatives relative to
the sum of the two probabilities. -/
theorem separate_ergodic_laws (S T : Mixing.System G X)
    (hact : S.act = T.act) (hS : S.IsErgodic) (hT : T.IsErgodic)
    (hne : S.measure ≠ T.measure) :
    ∃ E : Set X, MeasurableSet E ∧ (∀ᵐ x ∂S.measure, x ∈ E) ∧
      (∀ᵐ x ∂T.measure, x ∉ E) := by
  let ρ := S.measure + T.measure
  let f := S.measure.rnDeriv ρ
  have hSρ : S.measure ≤ ρ := fun A ↦ by
    rw [show ρ = S.measure + T.measure from rfl, Measure.add_apply]
    exact le_self_add
  have hTρ : T.measure ≤ ρ := fun A ↦ by
    rw [show ρ = S.measure + T.measure from rfl, Measure.add_apply]
    exact le_add_self
  have hv (g : G) : MeasurePreserving (S.act g) T.measure T.measure := by
    rw [hact]
    exact T.preserves g
  have hρ (g : G) : MeasurePreserving (S.act g) ρ ρ := by
    refine ⟨(S.preserves g).measurable,?_⟩
    rw [show ρ = _ from rfl, Measure.map_add _ _ (S.preserves g).measurable,
      (S.preserves g).map_eq,(hv g).map_eq]
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hinv (g : G) : f ∘ S.act g =ᵐ[ρ] f :=
    (S.preserves g).rnDeriv_comp_aeEq (hρ g)
  obtain ⟨c,hc⟩ := Mixing.System.ae_eq_const_of_invariance hS hf
    (fun g ↦ (hinv g).filter_mono (ae_mono hSρ))
  obtain ⟨d,hd⟩ := Mixing.System.ae_eq_const_of_invariance hT hf
    (fun g ↦ by rw [← hact]; exact (hinv g).filter_mono (ae_mono hTρ))
  have hcd : c ≠ d := by
    rintro rfl
    have he : f =ᵐ[ρ] Function.const X c := ae_add_measure_iff.mpr ⟨hc,hd⟩
    have he' : S.measure = c • ρ := by
      ext A hA
      rw [← Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le hSρ)]
      change (∫⁻ x in A, f x ∂ρ) = _
      rw [lintegral_congr_ae (he.filter_mono (ae_mono Measure.restrict_le_self))]
      change (∫⁻ _ in A, c ∂ρ) = _
      rw [setLIntegral_const,Measure.smul_apply,smul_eq_mul]
    have hc₀ : c ≠ 0 := by
      intro hz
      have h := congrArg (fun μ : Measure X ↦ μ univ) he'
      simp [hz] at h
    have hac : T.measure ≪ S.measure := by
      intro A hA
      rw [he',Measure.smul_apply,smul_eq_mul] at hA
      exact measure_mono_null (Subset.rfl) (le_antisymm ((hTρ A).trans
        ((mul_eq_zero.mp hA).resolve_left hc₀).le) bot_le)
    have h := Mixing.System.eq_smul_of_invariant_absolutelyContinuous hS T.measure hv hac
    rw [measure_univ,one_smul] at h
    exact hne h.symm
  refine ⟨f ⁻¹' {c},hf (measurableSet_singleton _),hc,?_⟩
  filter_upwards [hd] with x hx
  exact fun h ↦ hcd ((show f x = c from h).symm.trans hx)

/-- A countable family of pairwise distinct ergodic laws on one action
admits genuinely pairwise disjoint measurable sets of full measure. -/
theorem disjoint_full_sets (S : ℕ → Mixing.System G X)
    (hact : ∀ i j, (S i).act = (S j).act) (he : ∀ i, (S i).IsErgodic)
    (hne : Function.Injective (fun i ↦ (S i).measure)) :
    ∃ D : ℕ → Set X, (∀ i, MeasurableSet (D i)) ∧
      (∀ i, ∀ᵐ x ∂(S i).measure, x ∈ D i) ∧
      Pairwise (fun i j ↦ _root_.Disjoint (D i) (D j)) := by
  classical
  have h (i j : ℕ) : ∃ E : Set X, MeasurableSet E ∧ (∀ᵐ x ∂(S i).measure, x ∈ E) ∧
      (i ≠ j → ∀ᵐ x ∂(S j).measure, x ∉ E) := by
    by_cases h : i = j
    · exact ⟨univ, .univ, Eventually.of_forall (fun _ ↦ mem_univ _),fun e ↦ (e h).elim⟩
    obtain ⟨E,hE,hi,hj⟩ := separate_ergodic_laws _ _ (hact i j) (he i) (he j) (hne.ne h)
    exact ⟨E,hE,hi,fun _ ↦ hj⟩
  choose E hm hi hj using h
  let D (i : ℕ) := (⋂ j, E i j) ∩ (⋂ j, ⋂ (_ : j ≠ i), (E j i)ᶜ)
  refine ⟨D,fun i ↦ (MeasurableSet.iInter (hm i)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hm j i).compl),?_,?_⟩
  · intro i
    filter_upwards [ae_all_iff.mpr (hi i), ae_all_iff.mpr (fun j ↦
      ae_all_iff.mpr (hj j i))] with x hx hx'
    exact ⟨mem_iInter.mpr hx, mem_iInter.mpr fun j ↦ mem_iInter.mpr fun h ↦ hx' j h⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact mem_iInter.mp (mem_iInter.mp hy.2 i) hij (mem_iInter.mp hx.1 j)

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowCollision -/

/-! # Total-variation continuity versus separated translates -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing MeasureTheory Set Filter
open scoped ENNReal

variable {G X Z : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Z]

/-- Uniform domination by a family converging on all measurable sets
in total variation precludes a sequence of distinct ergodic laws. -/
theorem collision_of_domination
    (S : ℕ → Mixing.System G X) (hact : ∀ i j, (S i).act = (S j).act)
    (he : ∀ i, (S i).IsErgodic) (γ : Measure X) [IsProbabilityMeasure γ]
    (γ' : ℕ → Measure X) {a : ℝ} (ha : 0 < a)
    (hdom : ∀ i A, MeasurableSet A → a * (S i).measure.real A ≤ (γ' i).real A)
    (htv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ A, MeasurableSet A →
      |(γ' i).real A - γ.real A| ≤ ε) :
    ∃ i j, i ≠ j ∧ (S i).measure = (S j).measure := by
  by_contra hn
  have hi : Function.Injective (fun i ↦ (S i).measure) :=
    fun i j h ↦ Classical.byContradiction fun e ↦ hn ⟨i,j,e,h⟩
  obtain ⟨D,hm,hf,hd⟩ := disjoint_full_sets S hact he hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 (htv (a/2) (by linarith))
  have hb (i : ℕ) (hi : N ≤ i) : a/2 ≤ γ.real (D i) := by
    have h := hdom i _ (hm i)
    have hu : (S i).measure.real (D i) = 1 := by
      rw [Measure.real, measure_congr (show D i =ᵐ[(S i).measure] univ from
        eventuallyEqSet_iff.mpr ((hf i).mono fun _ hx ↦ iff_of_true hx (mem_univ _))),
        measure_univ,ENNReal.toReal_one]
    rw [hu,mul_one] at h
    linarith [(abs_le.mp (hN i hi _ (hm i))).2]
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (a/2))
  let I := Finset.Ico N (N+k)
  have hsum : (∑ i ∈ I, γ.real (D i)) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ hd h) (fun i _ ↦ hm i)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hle : (∑ _i ∈ I, a/2) ≤ 1 :=
    (Finset.sum_le_sum fun i hi ↦ hb i (Finset.mem_Ico.mp hi).1).trans hsum
  have hcard : I.card = k := by simp [I]
  rw [Finset.sum_const,hcard,nsmul_eq_mul] at hle
  exact ((div_lt_iff₀ (by linarith : 0 < a/2)).mp hk).not_ge hle

/-- Ergodicity on one coordinate forces a law invariant under that
coordinate's motion alone to be a product. -/
theorem product_of_vertical_invariance (μ : Measure (X × Z)) [IsProbabilityMeasure μ]
    (f : Z → Z) (hf : Ergodic f μ.snd)
    (hv : MeasurePreserving (Prod.map (id : X → X) f) μ μ) :
    μ = μ.fst.prod μ.snd := by
  apply Measure.ext_prod
  intro A B hA hB
  let D := (Prod.fst : X × Z → X) ⁻¹' A
  let ν := μ.restrict D
  have hd : MeasurableSet D := measurable_fst hA
  have hp : MeasurePreserving (Prod.map (id : X → X) f) ν ν := hv.restrict_preimage hd
  have hi : MeasurePreserving f ν.snd ν.snd := by
    refine ⟨hf.measurable,?_⟩
    change (ν.map Prod.snd).map f = ν.map Prod.snd
    rw [Measure.map_map hf.measurable measurable_snd]
    have hx := congrArg (fun ρ : Measure (X × Z) ↦ ρ.map Prod.snd) hp.map_eq
    rw [Measure.map_map measurable_snd hp.measurable] at hx
    exact hx
  have hac : ν.snd ≪ μ.snd :=
    Measure.absolutelyContinuous_of_le (Measure.snd_mono Measure.restrict_le_self)
  obtain ⟨c,hc⟩ := hf.eq_smul_of_absolutelyContinuous hi hac
  have hca : c = μ.fst A := by
    have hu := congrArg (fun ρ : Measure Z ↦ ρ univ) hc
    rw [Measure.snd_univ, Measure.smul_apply,smul_eq_mul,measure_univ (μ := μ.snd),mul_one] at hu
    rw [Measure.fst_apply hA]
    exact hu.symm.trans (Measure.restrict_apply_univ _)
  have hu := congrArg (fun ρ : Measure Z ↦ ρ B) hc
  rw [Measure.snd_apply hB,Measure.smul_apply,smul_eq_mul,hca] at hu
  unfold ν at hu
  rw [Measure.restrict_apply (measurable_snd hB),inter_comm] at hu
  rw [Measure.prod_prod]
  exact hu

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowVertical -/

/-! # The ergodic translated-law argument in Proposition 5.8 -/

section
noncomputable section

namespace LightMixing.Flow

open Mixing Filter MeasureTheory Set

variable {G X Z : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Z]

def translated (S : Mixing.System G X) (τ : X → X) (hτ : Measurable τ)
    (hc : ∀ g, τ ∘ S.act g = S.act g ∘ τ) : Mixing.System G X where
  measure := S.measure.map τ
  probability := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mpr inferInstance
  act := S.act
  act_one := S.act_one
  act_mul := S.act_mul
  preserves g := by
    refine ⟨(S.preserves g).measurable,?_⟩
    rw [Measure.map_map (S.preserves g).measurable hτ,← hc,
      ← Measure.map_map hτ (S.preserves g).measurable,(S.preserves g).map_eq]

theorem translated_ergodic (S : Mixing.System G X) (he : S.IsErgodic)
    (τ : X → X) (hτ : Measurable τ) (hc : ∀ g, τ ∘ S.act g = S.act g ∘ τ) :
    (translated S τ hτ hc).IsErgodic := by
  let T := translated S τ hτ hc
  have hp : MeasurePreserving τ S.measure T.measure := ⟨hτ,rfl⟩
  intro A hA h
  have hv (g : G) : S.act g ⁻¹' (τ ⁻¹' A) =ᵐ[S.measure] τ ⁻¹' A := by
    filter_upwards [hp.quasiMeasurePreserving.ae (h g)] with x hx
    change (τ (S.act g x) ∈ A) = (τ x ∈ A)
    rw [show τ (S.act g x) = S.act g (τ x) from congrFun (hc g) x]
    exact hx
  rw [eventuallyEmptyOrUniv_iff]
  rcases eventuallyEmptyOrUniv_iff.mp (he _ (hτ hA) hv) with h'|h'
  · exact Or.inl ((ae_map_iff hτ.aemeasurable hA).mpr h')
  · exact Or.inr ((ae_map_iff hτ.aemeasurable hA.compl).mpr h')

/-- In the ergodic case, a dominating probability continuous under vertical
translations forces independence. An arbitrary null sequence of distinct
times suffices, provided all its nonzero differences act ergodically. -/
theorem independence_of_vertical_continuity
    (S : Mixing.System G (X × Z)) (he : S.IsErgodic)
    (F : ℕ → Z ≃ᵐ Z) (hcomm : ∀ i g, Prod.map (id : X → X) (F i) ∘ S.act g =
      S.act g ∘ Prod.map id (F i))
    (herg : ∀ i j, i ≠ j → Ergodic ((F i).symm ∘ F j) S.measure.snd)
    (γ : Measure (X × Z)) [IsProbabilityMeasure γ] {a : ℝ} (ha : 0 < a)
    (hdom : ∀ A, MeasurableSet A → a * S.measure.real A ≤ γ.real A)
    (htv : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ A, MeasurableSet A →
      |(γ.map (Prod.map id (F i))).real A - γ.real A| ≤ ε) :
    S.measure = S.measure.fst.prod S.measure.snd := by
  let τ (i : ℕ) := Prod.map (id : X → X) (F i)
  have hm (i : ℕ) : Measurable (τ i) := measurable_id.prodMap (F i).measurable
  let T (i : ℕ) := translated S (τ i) (hm i) (hcomm i)
  have hd (i : ℕ) (A : Set (X × Z)) (hA : MeasurableSet A) :
      a * (T i).measure.real A ≤ (γ.map (τ i)).real A := by
    change a * (S.measure.map (τ i)).real A ≤ _
    simp only [Measure.real,Measure.map_apply (hm i) hA]
    exact hdom _ (hm i hA)
  obtain ⟨i,j,hij,heq⟩ := collision_of_domination T (fun _ _ ↦ rfl)
    (fun i ↦ translated_ergodic S he (τ i) (hm i) (hcomm i)) γ _ ha hd htv
  apply product_of_vertical_invariance _ _ (herg i j hij)
  let σ := Prod.map (id : X → X) (F i).symm
  have hs : Measurable σ := measurable_id.prodMap (F i).symm.measurable
  have hid : σ ∘ τ i = id := by
    funext x
    rcases x with ⟨x,z⟩
    simp [σ,τ]
  refine ⟨hs.comp (hm j),?_⟩
  change S.measure.map (σ ∘ τ j) = _
  rw [← Measure.map_map hs (hm j)]
  change S.measure.map (τ i) = S.measure.map (τ j) at heq
  rw [← heq,Measure.map_map hs (hm i),hid,Measure.map_id]

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowHahn -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X : Type*} [Group G] [MeasurableSpace X]

def FixedEvent (S : Mixing.System G X) (E : Set X) : Prop :=
  MeasurableSet E ∧ ∀ g, S.act g ⁻¹' E = E

/-- An invariant strict Hahn set separates two distinct finite invariant
measures of the same mass on a countable group action. -/
theorem invariant_strict_set [Countable G] (S : Mixing.System G X)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ g, MeasurePreserving (S.act g) μ μ)
    (hn : ∀ g, MeasurePreserving (S.act g) ν ν)
    (hu : μ univ = ν univ) (hne : μ ≠ ν) :
    ∃ E, FixedEvent S E ∧ μ E ≠ 0 ∧
      ∀ B ⊆ E, MeasurableSet B → μ B ≠ 0 → ν B < μ B := by
  let ρ := μ + ν
  have hμ : μ ≤ ρ := fun A ↦ by simp [ρ,Measure.add_apply]
  have hν : ν ≤ ρ := fun A ↦ by simp [ρ,Measure.add_apply]
  have hp (g : G) : MeasurePreserving (S.act g) ρ ρ := by
    refine ⟨(hm g).measurable,?_⟩
    rw [show ρ = μ + ν from rfl,Measure.map_add _ _ (hm g).measurable,
      (hm g).map_eq,(hn g).map_eq]
  let f := μ.rnDeriv ρ
  let k := ν.rnDeriv ρ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hk : Measurable k := Measure.measurable_rnDeriv _ _
  let A := {x | k x < f x}
  let E := ⋂ g, S.act g ⁻¹' A
  have ha : MeasurableSet A := measurableSet_lt hk hf
  have he : MeasurableSet E := MeasurableSet.iInter fun g ↦ (hm g).measurable ha
  have hi (g : G) : S.act g ⁻¹' E = E := by
    ext x
    simp only [E,mem_preimage,mem_iInter]
    constructor
    · intro h t
      have he : S.act (t*g⁻¹) (S.act g x) = S.act t x := by
        change (S.act (t*g⁻¹) ∘ S.act g) x = _
        rw [← S.act_mul,inv_mul_cancel_right]
      exact he ▸ h (t*g⁻¹)
    · intro h t
      simpa only [S.act_mul,Function.comp_apply] using h (t*g)
  have hsub : E ⊆ A := by
    intro x hx
    simpa [S.act_one] using mem_iInter.mp hx 1
  have hsub' : A ≤ᵐ[ρ] E := by
    have h1 (g : G) : f ∘ S.act g =ᵐ[ρ] f := (hm g).rnDeriv_comp_aeEq (hp g)
    have h2 (g : G) : k ∘ S.act g =ᵐ[ρ] k := (hn g).rnDeriv_comp_aeEq (hp g)
    filter_upwards [ae_all_iff.mpr h1,ae_all_iff.mpr h2] with x hx hy
    intro hxA
    refine mem_iInter.mpr fun g ↦ ?_
    change (k ∘ S.act g) x < (f ∘ S.act g) x
    rw [hx,hy]
    exact hxA
  have hmf (B : Set X) : ∫⁻ x in B, f x ∂ρ = μ B :=
    Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le hμ) _
  have hnk (B : Set X) : ∫⁻ x in B, k x ∂ρ = ν B :=
    Measure.setLIntegral_rnDeriv (Measure.absolutelyContinuous_of_le hν) _
  refine ⟨E,⟨he,hi⟩,?_,?_⟩
  · intro hzero
    apply hne
    apply Measure.eq_of_le_of_measure_univ_eq _ hu
    intro B
    have hμA : μ A = 0 := le_antisymm ((measure_mono_ae
      (hsub'.filter_mono (ae_mono hμ))).trans hzero.le) bot_le
    rw [← measure_sdiff_null hμA,← hmf,← hnk]
    refine le_trans ?_ (lintegral_mono_set (μ := ρ) (s := B \ A) (f := k) sdiff_subset)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet Aᶜ from ha.compl)
      |>.filter_mono (ae_mono (Measure.restrict_mono (show B \ A ⊆ Aᶜ from
        fun _ h ↦ h.2) le_rfl))] with x hx
    exact le_of_not_gt hx
  · intro B hb hmB hB
    rw [← hnk,← hmf]
    apply setLIntegral_strict_mono hmB (fun h ↦ hB (le_antisymm ((hμ B).trans h.le) bot_le)) hf
    · rw [hnk]
      exact measure_ne_top _ _
    exact Eventually.of_forall fun _ h ↦ hsub (hb h)

end LightMixing.Flow
end
end

/-! ## LightMixing.DegreeEscaping -/

/-! # Finite extensions of mixing actions of divisible abelian groups -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X Y : Type*} [CommGroup G] [Countable G] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y]
    {T : Mixing.System G X} {U : Mixing.System G Y} {q : Measure (X × X)}

/-- Any joining of the extension with itself above the product joining
is preserved by the action on the first coordinate separately. -/
theorem finite_extension_joining_separate (F : FactorMap T U)
    (hf : FiniteFibreModel T.measure F.toFun) (he : (U.prod U).IsErgodic)
    (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (hq : IsJoining T T q)
    (hproj : MeasurePreserving (Prod.map F.toFun F.toFun) q (U.measure.prod U.measure))
    (g : G) : MeasurePreserving (Prod.map (T.act g) id) q q := by
  let _ := hq.probability
  let L := Prod.map (T.act g) (id : X → X)
  have hm : Measurable L := (T.preserves g).measurable.prodMap measurable_id
  have hinv (s : G) : MeasurePreserving (T.prodAct T s) (q.map L) (q.map L) := by
    have h := hq.invariant s
    refine ⟨h.measurable,?_⟩
    have hc : T.prodAct T s ∘ L = L ∘ T.prodAct T s := by
      funext z
      apply Prod.ext
      · change (T.act s ∘ T.act g) z.1 = (T.act g ∘ T.act s) z.1
        rw [← T.act_mul,← T.act_mul,mul_comm]
      · rfl
    rw [Measure.map_map h.measurable hm,hc,← Measure.map_map hm h.measurable,h.map_eq]
  refine ⟨hm,Eq.symm ?_⟩
  by_contra hne
  have hu : q univ = q.map L univ := by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  obtain ⟨A,⟨hA,ha⟩,hpos,hstrict⟩ := Flow.invariant_strict_set (T.prod T) q (q.map L)
    hq.invariant hinv hu hne
  have hstable : L ⁻¹' A =ᵐ[q] A := (Rows.separate F hf he hdiv hA ha g).filter_mono
    (finite_extension_joining_ac F hf hq hproj).ae_le
  have ht := hstrict A (Subset.rfl) hA hpos
  rw [Measure.map_apply hm hA,measure_congr hstable] at ht
  exact lt_irrefl _ ht

/-- Every escaping graph limit of a finite extension of a mixing base has
range in the invariant subspace, tested on all measurable rectangles. -/
theorem finite_extension_escaping_separate (F : FactorMap T U)
    (hf : FiniteFibreModel T.measure F.toFun) (he : (U.prod U).IsErgodic)
    (hdiv : ∀ g : G, ∀ n : ℕ, 0 < n → ∃ a : G, a ^ n = g)
    (hmix : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ U.measure (A ∩ U.act g ⁻¹' B)) cofinite
        (𝓝 (U.measure A * U.measure B)))
    (g : G) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun s ↦ T.measure.real ((T.act g ⁻¹' A) ∩ T.act s ⁻¹' B) -
      T.measure.real (A ∩ T.act s ⁻¹' B)) cofinite (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro p hp
  obtain ⟨q,hq⟩ := T.exists_limitCoupling p
  let _ := hq.joining.probability
  have hproj : MeasurePreserving (Prod.map F.toFun F.toFun) q (U.measure.prod U.measure) := by
    have h := F.preserves.measurable
    refine ⟨h.prodMap h,?_⟩
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply (h.prodMap h) (hA.prod hB),preimage_prod_map_prod,Measure.prod_prod]
    have hl := hq.limit _ _ (h hA) (h hB)
    have hh (s : G) : T.measure ((F.toFun ⁻¹' A) ∩ T.act s ⁻¹' (F.toFun ⁻¹' B)) =
        U.measure (A ∩ U.act s ⁻¹' B) := by
      rw [← F.preserves.measure_preimage
        (hA.inter ((U.preserves s).measurable hB)).nullMeasurableSet,preimage_inter,
        ← preimage_comp,F.equivariant,preimage_comp]
    simp_rw [hh] at hl
    exact tendsto_nhds_unique hl ((hmix A B hA hB).mono_left hp)
  have hsep := finite_extension_joining_separate F hf he hdiv hq.joining hproj g
  have hrect : q.real ((T.act g ⁻¹' A) ×ˢ B) = q.real (A ×ˢ B) :=
    hsep.measureReal_preimage (hA.prod hB).nullMeasurableSet
  have hlim := (hq.real_limit ((T.preserves g).measurable hA) hB).sub (hq.real_limit hA hB)
  rwa [hrect,sub_self] at hlim

end LightMixing
end
end

/-! ## LightMixing.DegreeParameter -/

/-! # Conditional laws over the character parameter -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

open scoped ProbabilityTheory

def parameter : Mixing.System GroupSum Ω where
  measure := ρ
  probability := inferInstance
  act _ := id
  act_one := rfl
  act_mul := by intros; rfl
  preserves _ := MeasurePreserving.id _

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {T : Mixing.System GroupSum Z} (F : FactorMap T action)

def first : FactorMap T parameter where
  toFun := Prod.fst ∘ F.toFun
  preserves := measurePreserving_fst.comp F.preserves
  equivariant := by
    intro g
    rw [Function.comp_assoc,F.equivariant g]
    rfl

abbrev kernel := (first F).conditionalKernel

theorem kernel_preserves :
    ∀ᵐ ω ∂ρ, ∀ g, MeasurePreserving (T.act g) (kernel F ω) (kernel F ω) := by
  filter_upwards [ae_all_iff.mpr (first F).ae_conditionalKernel_equivariant] with ω hω
  exact fun g ↦ ⟨(T.preserves g).measurable,hω g⟩

theorem kernel_second :
    ∀ᵐ ω ∂ρ, MeasurePreserving (Prod.snd ∘ F.toFun) (kernel F ω) ν := by
  let f := Prod.snd ∘ F.toFun
  have hm : Measurable f := measurable_snd.comp F.preserves.measurable
  have he : (kernel F).map f =ᵐ[ρ] Kernel.const Ω ν := by
    apply Kernel.compProd_eq_iff.mp
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.compProd_apply_prod hA hB,Measure.compProd_apply_prod hA hB]
    simp_rw [Kernel.map_apply' _ hm _ hB,Kernel.const_apply]
    change (∫⁻ ω in A, (first F).conditionalKernel ω (f ⁻¹' B) ∂parameter.measure) = _
    rw [← Measure.compProd_apply_prod hA (hm hB),(first F).compProd_conditionalKernel,
      coordinateGraph,Measure.map_apply (show Measurable (fun z ↦ ((first F).toFun z,z)) from
        (first F).preserves.measurable.prodMk measurable_id) (hA.prod (hm hB)),setLIntegral_const]
    change T.measure (F.toFun ⁻¹' (A ×ˢ B)) = _
    rw [F.preserves.measure_preimage (hA.prod hB).nullMeasurableSet]
    change ρ.prod ν (A ×ˢ B) = _
    rw [Measure.prod_prod,mul_comm]
  filter_upwards [he] with ω hw
  refine ⟨hm,?_⟩
  rw [Kernel.map_apply _ hm,Kernel.const_apply] at hw
  exact hw

theorem kernel_finite (hf : FiniteFibreModel T.measure F.toFun) :
    ∀ᵐ ω ∂ρ, FiniteFibreModel (kernel F ω) (Prod.snd ∘ F.toFun) := by
  obtain ⟨C,hC,hf⟩ := hf
  rw [← (first F).comp_conditionalKernel] at hC
  filter_upwards [(first F).ae_conditionalKernel_fibre,Measure.ae_ae_of_ae_comp hC] with ω hw hc
  refine ⟨C ∩ (first F).toFun ⁻¹' {ω},hc.and hw,?_⟩
  intro y
  apply (hf (ω,y)).subset
  rintro z ⟨⟨hz,hω⟩,hy⟩
  exact ⟨hz,Prod.ext hω hy⟩

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeDescent -/

/-! # Disintegrating correlations after descent to the split summand -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {T : Mixing.System GroupSum Z} (F : FactorMap T action)

theorem kernel_action
    (hf : ∀ᵐ x ∂action.measure, ∃ D : Finset Z, ∀ᵐ z ∂F.conditionalKernel x, z ∈ D)
    (g : GroupSum) :
    ∀ᵐ ω ∂ρ, ∀ᵐ z ∂kernel F ω, T.act g z = T.act (split (ψ ω g)) z := by
  have h₀ : ∀ᵐ x ∂action.measure, ∀ k, ψ x.1 k = 1 → action.act k x = x := by
    filter_upwards with x
    intro k hk
    change α k x = x
    rw [α,hk,bernoulli.act_one]
    rfl
  have hs := finite_extension_factors_through_split_kernel F hf sum_divisible
    (fun x ↦ ψ x.1) split (fun x ↦ split_ψ x.1) h₀
  have hu : ∀ᵐ z ∂T.measure, T.act g z = T.act (split (ψ ((first F).toFun z) g)) z := by
    let L := fun (d : D) (z : Z) ↦ T.act (split (.ofAdd d)) z
    have hm : Measurable (Function.uncurry L) := measurable_from_prod_countable_right
      (fun d ↦ (T.preserves (split (.ofAdd d))).measurable)
    have h' : Measurable (fun z ↦ T.act (split (ψ ((first F).toFun z) g)) z) :=
      hm.comp (((ψ_meas g).comp (first F).preserves.measurable).prodMk measurable_id)
    have he := measurableSet_eq_fun (T.preserves g).measurable h'
    rw [← F.comp_conditionalKernel]
    apply (Measure.ae_comp_iff he).mpr
    filter_upwards [hs,F.ae_conditionalKernel_fibre] with x hx h'
    filter_upwards [hx,h'] with z hz heq
    change T.act g z = T.act (split (ψ (F.toFun z).1 g)) z
    rw [heq]
    exact hz g
  rw [← (first F).comp_conditionalKernel] at hu
  filter_upwards [Measure.ae_ae_of_ae_comp hu,(first F).ae_conditionalKernel_fibre] with ω hw hf'
  filter_upwards [hw,hf'] with z hz he
  rwa [he] at hz

def component (C : Set Z) (ω : Ω) := (kernel F ω).real C

theorem component_integrable {C : Set Z} (hC : MeasurableSet C) :
    Integrable (component F C) ρ :=
  Integrable.of_bound ((kernel F).measurable_coe hC).ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs,component,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

theorem component_integral {C : Set Z} (hC : MeasurableSet C) :
    T.measure.real C = ∫ ω, component F C ω ∂ρ := by
  change (T.measure C).toReal = _
  rw [← (first F).comp_conditionalKernel]
  change ((ρ.bind (kernel F)) C).toReal = _
  rw [Measure.bind_apply hC (kernel F).aemeasurable,
    ← integral_toReal ((kernel F).measurable_coe hC).aemeasurable
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl

theorem component_eq (A B : Set Z) (ω : Ω) (g : GroupSum)
    (hg : ∀ᵐ z ∂kernel F ω, T.act g z = T.act (split (ψ ω g)) z) :
    component F (A ∩ T.act g ⁻¹' B) ω =
      (kernel F ω).real (A ∩ T.act (split (ψ ω g)) ⁻¹' B) := by
  apply measureReal_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [hg] with z hz
  simp [hz]

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeRemote -/

/-! # A uniform bound for fibres of the random homomorphism -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

def level (g : GroupSum) (d : D) : Set Ω := {ω | (ψ ω g).toAdd = d}

theorem level_meas (g : GroupSum) (d : D) : MeasurableSet (level g d) :=
  (ψ_meas g) (measurableSet_singleton _)

theorem level_shift (g : GroupSum) (d : D) (j n : ℕ) :
    (twist j n + ·) ⁻¹' level g (d + n • g.toAdd.2 j) = level g d := by
  ext ω
  change (ψ (twist j n + ω) g).toAdd = _ ↔ _
  rw [ψ_twist,add_left_inj]
  rfl

/-- A large atom of the evaluation law forces a common exponent bound
on every tail coordinate. -/
theorem large_atom_tail {g : GroupSum} {d : D} {L : ℕ}
    (h : 1 < (L : ℝ) * ρ.real (level g d)) : L.factorial • g.toAdd.2 = 0 := by
  apply Finsupp.ext
  intro j
  rw [Finsupp.smul_apply,Finsupp.zero_apply]
  let x := g.toAdd.2 j
  let C := fun i : Fin L ↦ level g (d + i.val • x)
  have hm (i : Fin L) : MeasurableSet (C i) := level_meas _ _
  have hs (i : Fin L) : ρ.real (C i) = ρ.real (level g d) := by
    rw [← (measurePreserving_add_left ρ (twist j i.val)).measureReal_preimage
      (hm i).nullMeasurableSet]
    unfold C x
    rw [level_shift]
  by_contra hne
  have hi {a b : Fin L} (hab : a < b) : a.val • x ≠ b.val • x := by
    intro he
    have hlt := Fin.isLt b
    have hl : a.val < b.val := hab
    have hd := Nat.dvd_factorial (by omega : 0 < b.val - a.val) (by omega : b.val-a.val ≤ L)
    obtain ⟨m,hm⟩ := hd
    apply hne
    change L.factorial • x = 0
    have hzero : (b.val - a.val) • x = 0 := by
      apply add_left_cancel (a := a.val • x)
      rw [← add_smul,Nat.add_sub_of_le hl.le,add_zero,he]
    rw [hm,mul_comm,mul_smul,hzero,smul_zero]
  have hdis : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := by
    intro i k hne'
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    have he : d + i.val • x = d + k.val • x :=
      (show (ψ ω g).toAdd = _ from h₁).symm.trans h₂
    rcases lt_or_gt_of_ne hne' with hlt|hgt
    · exact hi hlt (add_left_cancel he)
    · exact hi hgt (add_left_cancel he.symm)
  have hb : ρ.real (⋃ i, C i) ≤ 1 := measureReal_le_one
  rw [measureReal_iUnion_fintype hdis hm (fun i ↦ measure_ne_top _ _)] at hb
  simp only [hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  exact h.not_ge hb

theorem large_atom_first {g : GroupSum} {d : D} {L : ℕ}
    (h : 1 < (L : ℝ) * ρ.real (level g d)) :
    L.factorial • (g.toAdd.1 - d) = 0 := by
  have hn : (level g d).Nonempty := by
    by_contra h'
    simp [not_nonempty_iff_eq_empty.mp h'] at h
    linarith
  obtain ⟨ω,hω⟩ := hn
  have ht := congrArg (fun x ↦ L.factorial • x)
    (show g.toAdd.1 + evaluate ω g.toAdd.2 = d from hω)
  simp only [smul_add,← map_nsmul,large_atom_tail h,map_zero,add_zero] at ht
  rw [smul_sub,ht,sub_self]

theorem bounded_prefix_finite {q : ℕ} (hq : 0 < q) (N : ℕ) (d : D) :
    {g : GroupSum | q • (g.toAdd.1 - d) = 0 ∧ q • g.toAdd.2 = 0 ∧
      ∀ j, N ≤ j → g.toAdd.2 j = 0}.Finite := by
  let S := {x : D | q • x = 0}
  let _ : Finite S := (finite_torsion hq).to_subtype
  let P := {g : GroupSum | q • (g.toAdd.1 - d) = 0 ∧ q • g.toAdd.2 = 0 ∧
      ∀ j, N ≤ j → g.toAdd.2 j = 0}
  let f : P → S × (Fin N → S) := fun g ↦
    (⟨g.val.toAdd.1 - d,g.property.1⟩,fun i ↦ ⟨g.val.toAdd.2 i.val,by
      have he := congrArg (fun v : Tail ↦ v i.val) g.property.2.1
      simpa [S] using he⟩)
  have hi : Function.Injective f := by
    intro g k he
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact sub_left_inj.mp (congrArg (fun z ↦ z.1.val) he)
    apply Finsupp.ext
    intro j
    by_cases hj : j < N
    · exact congrArg (fun z ↦ (z.2 ⟨j,hj⟩).val) he
    rw [g.property.2.2 j (by omega),k.property.2.2 j (by omega)]
  exact Set.finite_coe_iff.mp (Finite.of_injective f hi)

/-- For a fixed prefix, every sufficiently remote element either has a
nonzero coordinate beyond the prefix or has small probability of any
prescribed value. -/
theorem small_or_remote (d : D) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in (cofinite : Filter GroupSum), ρ.real (level g d) < ε ∨
      ∃ j, N ≤ j ∧ g.toAdd.2 j ≠ 0 := by
  obtain ⟨L,hL⟩ := exists_nat_gt (1 / ε)
  filter_upwards [(bounded_prefix_finite (Nat.factorial_pos L) N d).compl_mem_cofinite] with g hg
  by_cases h : ρ.real (level g d) < ε
  · exact Or.inl h
  right
  by_contra! h'
  have hlarge := ((div_lt_iff₀ hε).mp hL).trans_le
    (mul_le_mul_of_nonneg_left (le_of_not_gt h) (Nat.cast_nonneg L))
  exact hg ⟨large_atom_first hlarge,large_atom_tail hlarge,h'⟩

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeTranslate -/

/-! # Translation continuity uniformly in remote coordinates -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

theorem twist_small (j n : ℕ → ℕ) (hj : ∀ i, i ≤ j i) :
    Tendsto (fun i ↦ twist (j i) (n i)) atTop (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro v
  have hj' : Tendsto j atTop cofinite := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_atTop_mono hj tendsto_id
  apply tendsto_const_nhds.congr'
  filter_upwards [hj'.eventually v.support.finite_toSet.compl_mem_cofinite] with i hi
  change (0 : D) = n i • v (j i)
  rw [Finsupp.notMem_support_iff.mp hi,smul_zero]

set_option maxHeartbeats 600000 in
theorem translation_small {F : Ω → ℝ} (hf : Integrable F ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ n : ℕ, (∫ ω, |F (twist j n + ω) - F ω| ∂ρ) < ε := by
  by_contra! hn
  choose j hj n hn using hn
  let L := fun u : Ω ↦ (⟨fun x ↦ u + x, continuous_const.add continuous_id⟩ : ContinuousMap Ω Ω)
  have hc : Continuous L :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun z : Ω × Ω ↦ z.1 + z.2)
      exact continuous_fst.add continuous_snd)
  let f := hf.toL1 F
  let M := fun u : Ω ↦ Lp.compMeasurePreserving (fun x ↦ u+x)
    (measurePreserving_add_left ρ u) f
  have hl : Tendsto (fun i ↦ M (twist (j i) (n i))) atTop (𝓝 (M 0)) :=
    tendsto_const_nhds.compMeasurePreservingLp ((hc.tendsto 0).comp (twist_small j n hj))
      (fun i ↦ measurePreserving_add_left ρ _) (measurePreserving_add_left ρ 0) (by norm_num)
  have hM (u : Ω) : ⇑(M u) =ᵐ[ρ] (fun ω ↦ F (u + ω)) := by
    have h := measurePreserving_add_left ρ u
    filter_upwards [Lp.coeFn_compMeasurePreserving f h,
      h.quasiMeasurePreserving.ae hf.coeFn_toL1] with ω hw hw'
    exact hw.trans hw'
  have he : M 0 = f := by
    apply Lp.ext
    filter_upwards [hM 0,hf.coeFn_toL1] with ω hw hw'
    rw [hw,zero_add]
    exact hw'.symm
  rw [he] at hl
  obtain ⟨i,hi⟩ := ((Metric.tendsto_nhds.mp hl) ε hε).exists
  rw [dist_eq_norm,L1.norm_eq_integral_norm] at hi
  apply (hn i).not_gt
  refine lt_of_eq_of_lt (integral_congr_ae ?_) hi
  filter_upwards [Lp.coeFn_sub (M (twist (j i) (n i))) f,
    hM (twist (j i) (n i)),hf.coeFn_toL1] with ω h₁ h₂ h₃
  change f ω = F ω at h₃
  rw [h₁,Pi.sub_apply,h₂,h₃,Real.norm_eq_abs]

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreePair -/

/-! # Cancellation for the two levels interchanged by the involution -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

theorem translated_integral {F : Ω → ℝ} (hf : Integrable F ρ)
    (g : GroupSum) (d : D) (j n : ℕ) (hn : n • g.toAdd.2 j = h) :
    |(∫ ω in level g d, F ω ∂ρ) - (∫ ω in level g (d+h), F ω ∂ρ)| ≤
      ∫ ω, |F (twist j n + ω) - F ω| ∂ρ := by
  let t := twist j n
  let τ := fun ω : Ω ↦ t + ω
  have hp := measurePreserving_add_left ρ t
  have hi : Integrable (fun ω ↦ F (τ ω)) ρ := (hp.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hm : τ ⁻¹' level g (d+h) = level g d := by
    rw [← hn]
    exact level_shift g d j n
  have he : (∫ ω in level g (d+h), F ω ∂ρ) = ∫ ω in level g d, F (τ ω) ∂ρ := by
    rw [← integral_indicator (level_meas _ _),
      ← hp.integral_comp (MeasurableEquiv.addLeft t).measurableEmbedding,
      ← integral_indicator (level_meas _ _)]
    apply integral_congr_ae
    filter_upwards with ω
    change (level g (d+h)).indicator F (τ ω) = _
    by_cases hw : ω ∈ level g d
    · have hw' : τ ω ∈ level g (d+h) := show ω ∈ τ ⁻¹' level g (d+h) from hm.symm ▸ hw
      rw [indicator_of_mem hw',indicator_of_mem hw]
    have hw' : τ ω ∉ level g (d+h) := show ω ∉ τ ⁻¹' level g (d+h) from hm.symm ▸ hw
    rw [indicator_of_notMem hw',indicator_of_notMem hw]
  rw [he,abs_sub_comm,← integral_sub hi.integrableOn hf.integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral (hi.sub hf).abs (Eventually.of_forall fun _ ↦ abs_nonneg _))

theorem pair_cancellation {F : Ω → ℝ} (hf : Integrable F ρ) (hb : ∀ ω, |F ω| ≤ 1) (d : D) :
    Tendsto (fun g ↦ (∫ ω in level g d, F ω ∂ρ) - (∫ ω in level g (d+h), F ω ∂ρ))
      cofinite (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := translation_small hf hε
  have hδ : 0 < ε / 2 := by positivity
  filter_upwards [small_or_remote d N hδ,small_or_remote (d+h) N hδ] with g hg hg'
  rw [Real.dist_eq,sub_zero]
  by_cases hr : ∃ j, N ≤ j ∧ g.toAdd.2 j ≠ 0
  · obtain ⟨j,hj,hx⟩ := hr
    obtain ⟨n,hn⟩ := hits_h hx
    exact lt_of_le_of_lt (translated_integral hf g d j n hn) (hN j hj n)
  have hsmall (b : D) : |∫ ω in level g b, F ω ∂ρ| ≤ ρ.real (level g b) := by
    simpa using norm_setIntegral_le_of_norm_le_const (f := F) (measure_lt_top ρ (level g b))
      (fun ω _ ↦ show ‖F ω‖ ≤ 1 from hb ω)
  apply lt_of_le_of_lt (abs_sub _ _)
  linarith [hg.resolve_right hr,hg'.resolve_right hr,hsmall d,hsmall (d+h)]

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeAnti -/

/-! # Integrating antisymmetric truncations -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

def trunc (F : D → Ω → ℝ) (g : GroupSum) (C : Finset D) (ω : Ω) : ℝ :=
  ∑ d ∈ C, (level g d).indicator (F d) ω

theorem trunc_eq (F : D → Ω → ℝ) (g : GroupSum) (C : Finset D) (ω : Ω) :
    trunc F g C ω = if (ψ ω g).toAdd ∈ C then F (ψ ω g).toAdd ω else 0 := by
  unfold trunc
  split_ifs with hd
  · rw [Finset.sum_eq_single_of_mem _ hd]
    · exact indicator_of_mem (show ω ∈ level g (ψ ω g).toAdd from rfl) _
    · intro b _ hb
      exact indicator_of_notMem (show ω ∉ level g b from Ne.symm hb) _
  apply Finset.sum_eq_zero
  intro b hb
  apply indicator_of_notMem
  intro he
  exact hd ((show (ψ ω g).toAdd = b from he).symm ▸ hb)

theorem trunc_integrable {F : D → Ω → ℝ} (hf : ∀ d, Integrable (F d) ρ)
    (g : GroupSum) (C : Finset D) : Integrable (trunc F g C) ρ :=
  integrable_finsetSum _ fun d _ ↦ (hf d).indicator (level_meas _ _)

theorem trunc_tends {F : D → Ω → ℝ} (hf : ∀ d, Integrable (F d) ρ)
    (ha : ∀ d ω, F (d+h) ω = -F d ω) (hb : ∀ d ω, |F d ω| ≤ 1)
    (C : Finset D) (hC : ∀ d ∈ C, d+h ∈ C) :
    Tendsto (fun g ↦ ∫ ω, trunc F g C ω ∂ρ) cofinite (𝓝 0) := by
  let J := fun d g ↦ (∫ ω in level g d, F d ω ∂ρ) - (∫ ω in level g (d+h), F d ω ∂ρ)
  have ht : Tendsto (fun g ↦ ∑ d ∈ C, J d g) cofinite (𝓝 (∑ _d ∈ C, (0 : ℝ))) :=
    tendsto_finsetSum C (fun d _ ↦ pair_cancellation (hf d) (hb d) d)
  rw [Finset.sum_const_zero] at ht
  have hh := ht.div_const (2 : ℝ)
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards with g
  have h₁ : (∑ d ∈ C, ∫ ω in level g (d+h), F d ω ∂ρ) =
      ∑ d ∈ C, -(∫ ω in level g d, F d ω ∂ρ) := by
    refine Finset.sum_bij (fun d _ ↦ d+h) hC (fun _ _ _ _ h ↦ add_right_cancel h) ?_ ?_
    · intro d hd
      exact ⟨d+h,hC d hd,by rw [add_assoc,twice_h,add_zero]⟩
    intro d _
    simp only [ha,integral_neg,neg_neg]
  unfold J trunc
  rw [Finset.sum_sub_distrib,h₁,Finset.sum_neg_distrib,
    integral_finsetSum C (fun d _ ↦ (hf d).indicator (level_meas g d))]
  simp only [integral_indicator (level_meas _ _)]
  ring

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeTruncate -/

/-! # Truncating an almost everywhere decaying family -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

theorem finite_truncation {F : D → Ω → ℝ} (hm : ∀ d, Measurable (F d))
    (hl : ∀ᵐ ω ∂ρ, Tendsto (fun d ↦ F d ω) cofinite (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : Finset D) (B : Set Ω), MeasurableSet B ∧ ρ.real B < δ ∧
      (∀ d ∈ C, d+h ∈ C) ∧ ∀ ω ∉ B, ∀ d ∉ C, |F d ω| < δ := by
  let bad := fun S : Finset D ↦ ⋃ d : D, ⋃ (_ : d ∉ S), {ω | δ ≤ |F d ω|}
  have hb (S) : MeasurableSet (bad S) := MeasurableSet.iUnion fun d ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_le measurable_const (hm d).norm
  have hg (S : Finset D) (ω : Ω) : ω ∉ bad S ↔ ∀ d ∉ S, |F d ω| < δ := by
    simp [bad]
  have hd : Antitone bad := by
    intro S T hST ω hω
    by_contra he
    exact (hg T ω).mpr (fun d hd ↦ (hg S ω).mp he d (fun h ↦ hd (hST h))) hω
  have hz : ρ (⋂ S, bad S) = 0 := by
    have ha : ∀ᵐ ω ∂ρ, ω ∉ ⋂ S, bad S := by
      filter_upwards [hl] with ω hω
      have he : ∀ᶠ d in cofinite, |F d ω| < δ := by
        simpa only [Real.dist_eq,sub_zero] using Metric.tendsto_nhds.mp hω δ hδ
      have hf := eventually_cofinite.mp he
      intro hbad
      apply (hg hf.toFinset ω).mpr _ (mem_iInter.mp hbad _)
      intro d hd
      by_contra hn
      exact hd (hf.mem_toFinset.mpr hn)
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using ha
  have ht := tendsto_measure_iInter_atTop (fun S ↦ (hb S).nullMeasurableSet)
    hd ⟨∅,measure_ne_top ρ _⟩
  rw [hz] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  obtain ⟨S,hS⟩ := (hr.eventually (gt_mem_nhds hδ)).exists
  refine ⟨S ∪ S.image (· + h), bad S,hb S,hS,?_,?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with h₁|h₂
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h₁)
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h₂
    rw [add_assoc,twice_h,add_zero]
    exact Finset.mem_union_left _ hb
  exact fun ω hw d hd ↦ (hg S ω).mp hw d (fun he ↦ hd (Finset.mem_union_left _ he))

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeEvaluation -/

/-! # Averaging antisymmetric functions over the random homomorphism -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

/-- For an antisymmetric family vanishing at infinity almost surely,
the random evaluation has mean tending to zero. -/
theorem evaluation_tends {F : D → Ω → ℝ}
    (hm : ∀ d, Measurable (F d)) (ha : ∀ d ω, F (d+h) ω = -F d ω)
    (hb : ∀ d ω, |F d ω| ≤ 1) (hl : ∀ᵐ ω ∂ρ, Tendsto (fun d ↦ F d ω) cofinite (𝓝 0)) :
    Tendsto (fun g ↦ ∫ ω, F (ψ ω g).toAdd ω ∂ρ) cofinite (𝓝 0) := by
  have hi (d : D) : Integrable (F d) ρ :=
    Integrable.of_bound (hm d).aestronglyMeasurable 1 (Eventually.of_forall (hb d))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,B,hB,hsmall,hC,ht⟩ := finite_truncation hm hl hδ
  filter_upwards [Metric.tendsto_nhds.mp (trunc_tends hi ha hb C hC) δ hδ] with g hg
  rw [Real.dist_eq,sub_zero] at hg ⊢
  let H := fun ω ↦ F (ψ ω g).toAdd ω
  have hm' : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hm
  have hmH : Measurable H := hm'.comp ((ψ_meas g).prodMk measurable_id)
  have hiH : Integrable H ρ := Integrable.of_bound hmH.aestronglyMeasurable 1
    (Eventually.of_forall (fun ω ↦ hb _ _))
  have hδB : Integrable (fun ω ↦ δ + B.indicator (1 : Ω → ℝ) ω) ρ :=
    (integrable_const δ).add ((integrable_const 1).indicator hB)
  have hpoint (ω : Ω) : |H ω - trunc F g C ω| ≤ δ + B.indicator (1 : Ω → ℝ) ω := by
    unfold H
    rw [trunc_eq]
    split_ifs with hd
    · rw [sub_self,abs_zero]
      exact add_nonneg hδ.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [sub_zero]
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw,Pi.one_apply]
      exact (hb _ _).trans (le_add_of_nonneg_left hδ.le)
    rw [indicator_of_notMem hw,add_zero]
    exact (ht ω hw _ hd).le
  have herror : |(∫ ω, H ω ∂ρ) - (∫ ω, trunc F g C ω ∂ρ)| ≤ δ + ρ.real B := by
    rw [← integral_sub hiH (trunc_integrable hi _ _)]
    apply abs_integral_le_integral_abs.trans
    apply (integral_mono (hiH.sub (trunc_integrable hi g C)).abs hδB hpoint).trans
    have hi₁ : Integrable (1 : Ω → ℝ) ρ := integrable_const 1
    rw [integral_add (integrable_const δ) (hi₁.indicator hB)]
    simp [integral_indicator_one hB]
  change |∫ ω, H ω ∂ρ| < ε
  have hbound := abs_sub_abs_le_abs_sub (∫ ω, H ω ∂ρ) (∫ ω, trunc F g C ω ∂ρ)
  unfold δ at *
  linarith

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeParameterEscape -/

/-! # Escaping the finite extension on almost every parameter fibre -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {T : Mixing.System GroupSum Z} (F : FactorMap T action)

theorem fibre_escape
    (hf : FiniteFibreModel T.measure F.toFun) {A B : Set Z} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∀ᵐ ω ∂ρ, Tendsto (fun d : D ↦
      (kernel F ω).real ((T.act (split invol) ⁻¹' A) ∩ T.act (split (.ofAdd d)) ⁻¹' B) -
      (kernel F ω).real (A ∩ T.act (split (.ofAdd d)) ⁻¹' B)) cofinite (𝓝 0) := by
  filter_upwards [kernel_preserves F,kernel_second F,kernel_finite F hf] with ω hp hm hω
  let V : Mixing.System Shift Z :=
    { measure := kernel F ω
      probability := inferInstance
      act := fun d ↦ T.act (split d)
      act_one := by rw [map_one,T.act_one]
      act_mul := by intro a b; rw [map_mul,T.act_mul]
      preserves := fun d ↦ hp (split d) }
  let π : FactorMap V bernoulli :=
    { toFun := Prod.snd ∘ F.toFun
      preserves := hm
      equivariant := by
        intro d
        change (Prod.snd ∘ F.toFun) ∘ T.act (split d) = _
        rw [Function.comp_assoc,F.equivariant]
        funext z
        simp only [Function.comp_apply,split_action] }
  have ht := finite_extension_escaping_separate π hω bernoulli_square_ergodic
    shift_divisible bernoulli_mixing invol hA hB
  exact ht.comp (Multiplicative.ofAdd.injective.tendsto_cofinite)

def fibreMass (A B : Set Z) (d : D) (ω : Ω) : ℝ :=
  (kernel F ω).real (A ∩ T.act (split (.ofAdd d)) ⁻¹' B)

def difference (A B : Set Z) (d : D) (ω : Ω) : ℝ :=
  fibreMass F A B (d+h) ω - fibreMass F A B d ω

theorem difference_meas {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) (d : D) :
    Measurable (difference F A B d) := by
  have hm (b : D) : Measurable (fibreMass F A B b) :=
    ((kernel F).measurable_coe (hA.inter ((T.preserves _).measurable hB))).ennreal_toReal
  exact (hm _).sub (hm _)

theorem difference_anti (A B : Set Z) (d : D) (ω : Ω) :
    difference F A B (d+h) ω = -difference F A B d ω := by
  rw [difference,difference,add_assoc,twice_h,add_zero,neg_sub]

theorem difference_bound (A B : Set Z) (d : D) (ω : Ω) :
    |difference F A B d ω| ≤ 1 := by
  have h₀ (b : D) : 0 ≤ fibreMass F A B b ω := measureReal_nonneg
  have h₁ (b : D) : fibreMass F A B b ω ≤ 1 := measureReal_le_one
  rw [difference,abs_le]
  constructor <;> linarith [h₀ d,h₀ (d+h),h₁ d,h₁ (d+h)]

theorem difference_eq {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ω : Ω) (hp : MeasurePreserving (T.act (split invol)) (kernel F ω) (kernel F ω)) (d : D) :
    difference F A B d ω =
      (kernel F ω).real ((T.act (split invol) ⁻¹' A) ∩ T.act (split (.ofAdd d)) ⁻¹' B) -
      (kernel F ω).real (A ∩ T.act (split (.ofAdd d)) ⁻¹' B) := by
  unfold difference fibreMass
  rw [← hp.measureReal_preimage
    (hA.inter ((T.preserves (split (.ofAdd (d+h)))).measurable hB)).nullMeasurableSet,
    preimage_inter,← preimage_comp,← T.act_mul,← map_mul,
    show Multiplicative.ofAdd (d+h) * invol = Multiplicative.ofAdd d from
      Multiplicative.toAdd.injective (show d+h+h = d by rw [add_assoc,twice_h,add_zero])]

theorem difference_tends (hf : FiniteFibreModel T.measure F.toFun)
    {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∀ᵐ ω ∂ρ, Tendsto (fun d ↦ difference F A B d ω) cofinite (𝓝 0) := by
  filter_upwards [fibre_escape F hf hA hB,kernel_preserves F] with ω hw hp
  exact hw.congr' (Eventually.of_forall fun d ↦ (difference_eq F hA hB ω (hp _) d).symm)

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeSymmetry -/

/-! # The asymptotic symmetry shared by every finite extension -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {T : Mixing.System GroupSum Z} (F : FactorMap T action)

theorem correlation_difference
    (hf : ∀ᵐ x ∂action.measure, ∃ D : Finset Z, ∀ᵐ z ∂F.conditionalKernel x, z ∈ D)
    {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) (g : GroupSum) :
    T.measure.real ((T.act (split invol) ⁻¹' A) ∩ T.act g ⁻¹' B) -
      T.measure.real (A ∩ T.act g ⁻¹' B) =
      ∫ ω, difference F A B (ψ ω g).toAdd ω ∂ρ := by
  have h₁ := ((T.preserves (split invol)).measurable hA).inter ((T.preserves g).measurable hB)
  have h₂ := hA.inter ((T.preserves g).measurable hB)
  rw [component_integral F h₁,component_integral F h₂,
    ← integral_sub (component_integrable F h₁) (component_integrable F h₂)]
  apply integral_congr_ae
  filter_upwards [kernel_action F hf g,kernel_preserves F] with ω hw hp
  rw [component_eq F _ _ ω g hw,component_eq F _ _ ω g hw,
    difference_eq F hA hB ω (hp _)]
  rfl

theorem extension_limit
    (hf : ∀ᵐ x ∂action.measure, ∃ D : Finset Z, ∀ᵐ z ∂F.conditionalKernel x, z ∈ D)
    {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ T.measure.real ((T.act (split invol) ⁻¹' A) ∩ T.act g ⁻¹' B) -
      T.measure.real (A ∩ T.act g ⁻¹' B)) cofinite (𝓝 0) := by
  simp_rw [correlation_difference F hf hA hB]
  exact evaluation_tends (difference_meas F hA hB) (difference_anti F A B)
    (difference_bound F A B) (difference_tends F (finite_model_of_conditional F hf) hA hB)

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeImpossible -/

/-! # Absence of finite support-generated extensions -/

section

noncomputable section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Pruefer

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {T : Mixing.System GroupSum Z} (F : FactorMap T action)

theorem event_symmetry
    (hf : ∀ᵐ x ∂action.measure, ∃ D : Finset Z, ∀ᵐ z ∂F.conditionalKernel x, z ∈ D)
    {p : Ultrafilter GroupSum} (hp : p ∈ freeUltrafilters GroupSum)
    {B : Set Z} (hB : MeasurableSet B) :
    T.eventLimit p hB ∘ T.act (split invol) =ᵐ[T.measure] T.eventLimit p hB := by
  let a := split invol
  have hi : Function.Involutive (T.act a) := by
    intro z
    change (T.act (split invol) ∘ T.act (split invol)) z = z
    rw [← T.act_mul,← map_mul,invol_sq,map_one,T.act_one]
    rfl
  have hm := T.preserves a
  let e : Z ≃ᵐ Z :=
    { toFun := T.act a
      invFun := T.act a
      left_inv := hi
      right_inv := hi
      measurable_toFun := hm.measurable
      measurable_invFun := hm.measurable }
  have hu := T.integrable_eventLimit p hB
  have hv := (hm.integrable_comp hu.aestronglyMeasurable).mpr hu
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ ↦ hv.integrableOn)
    (fun _ _ _ ↦ hu.integrableOn)
  intro A hA _
  have he : T.act a ⁻¹' (T.act a ⁻¹' A) = A := by
    rw [← preimage_comp,hi.comp_self,preimage_id]
  have hs := hm.setIntegral_preimage_emb e.measurableEmbedding (T.eventLimit p hB)
    (T.act a ⁻¹' A)
  rw [he] at hs
  refine hs.trans (sub_eq_zero.mp ?_)
  exact tendsto_nhds_unique
    ((T.tendsto_eventLimit p (hm.measurable hA) hB).sub (T.tendsto_eventLimit p hA hB))
    ((extension_limit F hf hA hB).mono_left hp)

theorem no_finite_extension
    (hf : ∀ᵐ x ∂action.measure, ∃ D : Finset Z, ∀ᵐ z ∂F.conditionalKernel x, z ∈ D) :
    ¬ T.IsSupportGenerated (freeUltrafilters GroupSum) :=
  not_support_generated_of_factor_symmetry F (split invol) R_nontrivial
    (fun _ hp _ hB ↦ event_symmetry F hf hp hB)

theorem no_finite_model (hf : FiniteFibreModel T.measure F.toFun) :
    ¬ T.IsSupportGenerated (freeUltrafilters GroupSum) :=
  no_finite_extension F (finite_conditional_of_model F hf)

end LightMixing.Pruefer
end
end

/-! ## LightMixing.DegreeNoFinite -/

/-! # Theorem 4.4. A binary weak limit with no finite support-generated extension -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

open Pruefer

/-- The group is written multiplicatively as a distinguished copy of the
dyadic torsion subgroup of the circle times a countable direct sum of copies.
The action and the escaping sequence are both explicit. The obstruction
allows arbitrary finite conditional supports with no uniform size bound. -/
theorem theorem4_4 :
    Function.Involutive Pruefer.R ∧
    ¬ Pruefer.R =ᵐ[Pruefer.action.measure] id ∧
    Tendsto Pruefer.impulse atTop cofinite ∧
    (∀ f g : Lp ℂ 2 Pruefer.action.measure,
      Tendsto (fun j ↦ inner ℂ f (Pruefer.action.koopmanRep (Pruefer.impulse j) g)) atTop
        (𝓝 (inner ℂ f ((2 : ℝ)⁻¹ • g +
          (2 : ℝ)⁻¹ • Lp.compMeasurePreserving Pruefer.R Pruefer.R_preserves g)))) ∧
    (∃ p ∈ freeUltrafilters Pruefer.GroupSum,
      ∀ f, ultrafilterOperator Pruefer.action.koopmanRep p f =
        (2 : ℝ)⁻¹ • f + (2 : ℝ)⁻¹ • Lp.compMeasurePreserving Pruefer.R Pruefer.R_preserves f) ∧
    ∀ {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
      {T : Mixing.System Pruefer.GroupSum Z} (F : FactorMap T Pruefer.action),
      (∀ᵐ x ∂Pruefer.action.measure, ∃ D : Finset Z, ∀ᵐ z ∂F.conditionalKernel x, z ∈ D) →
      ¬ T.IsSupportGenerated (freeUltrafilters Pruefer.GroupSum) :=
  ⟨R_involution,R_nontrivial,impulse_escapes,binary_wot,binary_limit,
    fun F ↦ no_finite_extension F⟩

end LightMixing
end
end
