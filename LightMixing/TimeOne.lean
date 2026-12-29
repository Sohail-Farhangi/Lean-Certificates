module

public import LightMixing.ErgodicComponents
public import LightMixing.LinearRoof
public import LightMixing.SpecialFlows

@[expose] public section

/-! ## LightMixing.ExamplesDescentChart -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


/-- Pulling a circle almost-everywhere assertion back to the real
line by summing over the countably many unit intervals. -/
theorem ae_mod_one {P : T → Prop} (h : ∀ᵐ u ∂volume, P u) :
    ∀ᵐ t : ℝ ∂volume, P (t:T) := by
  have hp : ∀ᵐ t : ℝ ∂volume.restrict (Ico (0:ℝ) 1), P (t:T) :=
    coe_preserves.quasiMeasurePreserving.ae h
  have hh := (ae_restrict_iff' measurableSet_Ico).mp hp
  have hk : ∀ᵐ t : ℝ ∂volume, ∀ k : ℤ, t - k ∈ Ico (0:ℝ) 1 → P ((t-k:ℝ):T) :=
    ae_all_iff.mpr fun k ↦ (measurePreserving_sub_right (volume : Measure ℝ) (k:ℝ)
      ).quasiMeasurePreserving.ae hh
  filter_upwards [hk] with t ht
  simpa only [AddCircle.coe_sub,coe_int,sub_zero] using
    ht ⌊t⌋ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

variable {Z : Type*} [MeasurableSpace Z] {R : Mixing.System (Multiplicative ℝ) Z}
    {a : ℝ} (S : Suspension R volume (rot a) roof)

def chart (z : Z) : T × T := ((S.chart z).1,((S.chart z).2:T))

theorem ae_chart {P : T × T → Prop} (hp : MeasurableSet {w | P w})
    (h : ∀ᵐ w ∂(volume : Measure T).prod volume, P w) :
    ∀ᵐ z ∂R.measure, P (chart S z) := by
  have hm : Measurable (fun p : T × ℝ ↦ (p.1,(p.2:T))) :=
    measurable_fst.prodMk ((AddCircle.continuous_mk' 1).measurable.comp measurable_snd)
  have hu : ∀ᵐ z ∂(volume : Measure T).prod (volume : Measure ℝ), P (z.1,(z.2:T)) := by
    apply (Measure.ae_prod_iff_ae_ae (hm hp)).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
    exact ae_mod_one hx
  obtain ⟨c,_,hc⟩ := S.dominated
  have hs : QuasiMeasurePreserving S.chart R.measure ((volume : Measure T).prod volume) :=
    ⟨S.embedding.measurable,fun A hA ↦ le_antisymm
      ((hc A).trans (by rw [Measure.smul_apply,hA,smul_zero])) bot_le⟩
  exact hs.ae hu

/-- An event invariant modulo null sets under integer times admits
a representative invariant at every point for every integer time. -/
theorem strict_integer {D : Set Z} (hD : MeasurableSet D)
    (hi : ∀ n : Multiplicative ℤ, (timeMap R 1).act n ⁻¹' D =ᵐ[R.measure] D) :
    ∃ A : Set Z, MeasurableSet A ∧ A =ᵐ[R.measure] D ∧
      ∀ k : ℤ, ∀ z, run R (k:ℝ) z ∈ A ↔ z ∈ A := by
  let A := ⋂ k : ℤ, run R (k:ℝ) ⁻¹' D
  refine ⟨A,MeasurableSet.iInter fun k ↦ (run_preserves R _).measurable hD,?_,?_⟩
  · have hv (k : ℤ) : run R (k:ℝ) ⁻¹' D =ᵐ[R.measure] D := by
      simpa only [timeMap,toAdd_ofAdd,mul_one] using hi (ofAdd k)
    have hu : ∀ᵐ z ∂R.measure, ∀ k : ℤ, run R (k:ℝ) z ∈ D ↔ z ∈ D :=
      ae_all_iff.mpr fun k ↦ (hv k).mono fun _ he ↦ iff_of_eq he
    filter_upwards [hu] with z hz
    exact propext (by simp only [A,mem_iInter,mem_preimage,hz,forall_const])
  · intro k z
    simp only [A,mem_iInter,mem_preimage,← run_add]
    constructor
    · intro h n
      simpa only [Int.cast_sub,sub_add_cancel] using h (n-k)
    · intro h n
      simpa only [Int.cast_add] using h (n+k)

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentUnit -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


theorem rep_zero : rep 0 = 0 := by simpa using rep_coe 0

def carry (t : ℝ) (u : T) : ℤ := ⌊rep u + t⌋

theorem height_carry (t : ℝ) (u : T) :
    rep (u + (t:T)) + (carry t u : ℝ) = rep u + t := by
  have h : u + (t:T) = (((rep u + t):ℝ):T) := by rw [AddCircle.coe_add,coe_rep]
  rw [h,rep_coe]
  exact Int.fract_add_floor _

theorem carry_add (s t : ℝ) (u : T) :
    carry (s+t) u = carry s (u + (t:T)) + carry t u := by
  have he : rep u + (s+t) = rep (u+(t:T)) + s + (carry t u:ℝ) := by
    linarith [height_carry t u]
  unfold carry
  rw [he,Int.floor_add_intCast]
  rfl

variable {X : Type*} [MeasurableSpace X] (V : Mixing.System (Multiplicative ℤ) X)

def advance (t : ℝ) (w : X × T) : X × T :=
  (V.act (ofAdd (carry t w.2)) w.1,w.2+(t:T))

theorem advance_zero (w : X × T) : advance V 0 w = w := by
  have hh : carry 0 w.2 = 0 := by
    rw [carry,add_zero,Int.floor_eq_zero_iff]
    exact rep_mem _
  simp [advance,hh,V.act_one]

theorem advance_add (s t : ℝ) (w : X × T) :
    advance V (s+t) w = advance V s (advance V t w) := by
  simp only [advance,carry_add,ofAdd_add,V.act_mul,Function.comp_apply,AddCircle.coe_add]
  rw [add_assoc,add_comm (t:T)]

theorem advance_measurable : Measurable (Function.uncurry (advance V)) := by
  let B := fun n : ℤ ↦ V.act (ofAdd n)
  have hm : Measurable (Function.uncurry B) :=
    measurable_from_prod_countable_right fun n ↦ (V.preserves _).measurable
  have hc : Measurable (fun z : ℝ × X × T ↦ carry z.1 z.2.2) :=
    Int.floor_mono.measurable.comp ((rep_measurable.comp measurable_snd.snd).add measurable_fst)
  exact (hm.comp (hc.prodMk measurable_snd.fst)).prodMk
    (measurable_snd.snd.add ((AddCircle.continuous_mk' 1).measurable.comp measurable_fst))

theorem advance_preserves (t : ℝ) :
    MeasurePreserving (advance V t) (V.measure.prod volume) (V.measure.prod volume) := by
  let B := fun u : T ↦ V.act (ofAdd (carry t u))
  have hm : Measurable (Function.uncurry B) :=
    ((advance_measurable V).comp (measurable_const.prodMk measurable_swap)).fst
  have hp := (rot_preserving (t:T)).skew_product (μc := V.measure) (μd := V.measure)
    (g := B) hm (Eventually.of_forall fun u ↦ (V.preserves _).map_eq)
  exact Measure.measurePreserving_swap.comp (hp.comp Measure.measurePreserving_swap)

/-- Constant-roof-one suspension, in half-open circle coordinates. -/
def unitSuspension : Mixing.System (Multiplicative ℝ) (X × T) where
  measure := V.measure.prod volume
  probability := inferInstance
  act g := advance V g.toAdd
  act_one := funext (advance_zero V)
  act_mul g k := funext (advance_add V g.toAdd k.toAdd)
  preserves g := advance_preserves V g.toAdd

theorem joint : Joint (unitSuspension V) := advance_measurable V

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentErgodic -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


variable {X : Type*} [MeasurableSpace X] (V : Mixing.System (Multiplicative ℤ) X)

theorem integer_action (g : Multiplicative ℤ) (x : X) :
    run (unitSuspension V) (g.toAdd:ℝ) (x,0) = (V.act g x,0) := by
  change advance V (g.toAdd:ℝ) (x,0) = _
  simp only [advance,carry,rep_zero,zero_add,Int.floor_intCast,ofAdd_toAdd,coe_int]

theorem at_height (x : X) (u : T) :
    run (unitSuspension V) (rep u) (x,0) = (x,u) := by
  change advance V (rep u) (x,0) = _
  simp [advance,carry,rep_zero,Int.floor_eq_zero_iff.mpr (rep_mem u),V.act_one,coe_rep]

/-- Ergodicity of the unit suspension. Invariance modulo null sets
is first replaced by strict invariance along whole real orbits. -/
theorem ergodic (he : V.IsErgodic) : (unitSuspension V).IsErgodic := by
  intro A hA hi
  obtain ⟨D,hD,hd,ht⟩ := Suspension.strict_invariant (joint V) hA (fun s ↦ hi (ofAdd s))
  let Q := (fun x : X ↦ (x,(0:T))) ⁻¹' D
  have hQ : MeasurableSet Q := hD.preimage (measurable_id.prodMk measurable_const)
  have hq (g) : V.act g ⁻¹' Q =ᵐ[V.measure] Q := by
    refine Eventually.of_forall fun x ↦ propext ?_
    change (V.act g x,(0:T)) ∈ D ↔ (x,(0:T)) ∈ D
    rw [← integer_action,ht]
  have hp : MeasurePreserving Prod.fst (unitSuspension V).measure V.measure :=
    measurePreserving_fst
  have hx (z : X × T) : z ∈ D ↔ z.1 ∈ Q := by
    change z ∈ D ↔ (z.1,(0:T)) ∈ D
    rw [← ht (rep z.2) (z.1,0),at_height]
  rw [eventuallyEmptyOrUniv_iff]
  rcases eventuallyEmptyOrUniv_iff.mp (he _ hQ hq) with h|h
  · left
    filter_upwards [hd,hp.quasiMeasurePreserving.ae h] with z hz hq'
    exact (iff_of_eq hz).mp ((hx z).mpr hq')
  · right
    filter_upwards [hd,hp.quasiMeasurePreserving.ae h] with z hz hq'
    exact fun h' ↦ hq' ((hx z).mp ((iff_of_eq hz).mpr h'))

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentLaw -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (R : Mixing.System (Multiplicative ℝ) Z)

/-- Change variables on the unit suspension of a joining. The last
coordinate is the state reached by running the original flow for
the current height. -/
def twist (p : (X × Z) × T) : (X × T) × Z :=
  ((p.1.1,p.2),run R (rep p.2) p.1.2)

variable {R}

theorem twist_measurable (hr : Joint R) :
    Measurable (twist (X := X) R) := by
  have hm : Measurable (Function.uncurry (run R)) := hr
  exact (measurable_fst.fst.prodMk measurable_snd).prodMk
    (hm.comp ((rep_measurable.comp measurable_snd).prodMk measurable_fst.snd))

def liftedLaw (R : Mixing.System (Multiplicative ℝ) Z) (μ : Measure (X × Z)) :=
  (μ.prod volume).map (twist R)

variable (K : Kernel X Z) [IsMarkovKernel K]

def movedKernel (hr : Joint R) : Kernel (X × T) Z where
  toFun p := (K p.1).map (run R (rep p.2))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hm : Measurable (Function.uncurry (run R)) := hr
    let B : Set ((X × T) × Z) := {p | run R (rep p.1.2) p.2 ∈ A}
    have hb : MeasurableSet B :=
      hA.preimage (hm.comp ((rep_measurable.comp measurable_fst.snd).prodMk measurable_snd))
    simp_rw [Measure.map_apply (run_preserves R _).measurable hA]
    exact Kernel.measurable_kernel_prodMk_left
      (κ := K.comap Prod.fst measurable_fst) hb

instance movedKernel_markov (hr : Joint R) : IsMarkovKernel (movedKernel K hr) where
  isProbabilityMeasure p := (Measure.isProbabilityMeasure_map_iff
    (run_preserves R (rep p.2)).measurable.aemeasurable).mpr inferInstance

/-- The disintegration of the lifted joining is given by pushing
each original conditional distribution forward by the height map. -/
theorem lift_disintegration (hr : Joint R) (ν : Measure X) [IsProbabilityMeasure ν] :
    liftedLaw R (ν ⊗ₘ K) = (ν.prod volume) ⊗ₘ (movedKernel K hr) := by
  ext A hA
  rw [liftedLaw,Measure.map_apply (twist_measurable hr) hA,Measure.prod_apply_symm
    ((twist_measurable hr) hA),Measure.compProd_apply hA,lintegral_prod_symm _
    (Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  apply lintegral_congr
  intro u
  have hm : Measurable (fun z : X × Z ↦ (z,u)) := measurable_id.prodMk measurable_const
  rw [Measure.compProd_apply (hm ((twist_measurable hr) hA))]
  apply lintegral_congr
  intro x
  change _ = ((K x).map (run R (rep u))) (Prod.mk (x,u) ⁻¹' A)
  rw [Measure.map_apply (run_preserves R _).measurable (measurable_prodMk_left hA)]
  rfl

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentJoining -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {V : Mixing.System (Multiplicative ℤ) X} {R : Mixing.System (Multiplicative ℝ) Z}
    {μ : Measure (X × Z)} (h : IsJoining V (timeMap R 1) μ)

theorem intertwines (g : Multiplicative ℝ) :
    twist R ∘ (unitSuspension h.system).act g =
      (unitSuspension V).prodAct R g ∘ twist R := by
  funext w
  rcases w with ⟨⟨x,z⟩,u⟩
  change ((_,_),run R (rep (u+(g.toAdd:T)))
      (run R (((carry g.toAdd u:ℤ):ℝ) * 1) z)) =
    ((_,_),run R g.toAdd (run R (rep u) z))
  rw [mul_one,← run_add,← run_add,height_carry,add_comm (rep u)]
  rfl

theorem run_at_height_preserves (hr : Joint R) :
    MeasurePreserving (fun p : Z × T ↦ run R (rep p.2) p.1) (R.measure.prod volume)
      R.measure := by
  have hm : Measurable (Function.uncurry (run R)) := hr
  let f := fun u : T ↦ run R (rep u)
  have hf : Measurable (Function.uncurry f) :=
    hm.comp ((rep_measurable.comp measurable_fst).prodMk measurable_snd)
  have hp := (MeasurePreserving.id (volume : Measure T)).skew_product
    (μc := R.measure) (μd := R.measure) (g := f) hf
    (Eventually.of_forall fun u ↦ (run_preserves R _).map_eq)
  exact measurePreserving_snd.comp (hp.comp Measure.measurePreserving_swap)

include h in
/-- Suspending a joining and changing coordinates yields a joining
of the original real flow with the unit suspension of the other system. -/
theorem liftedJoining (hr : Joint R) :
    IsJoining (unitSuspension V) R (liftedLaw R μ) := by
  have := h.probability
  have hm : Measurable (twist (X := X) R) := twist_measurable hr
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,fun g ↦ ?_⟩
  · rw [liftedLaw,Measure.map_map measurable_fst hm]
    exact (h.fst.prod (MeasurePreserving.id volume)).map_eq
  · rw [liftedLaw,Measure.map_map measurable_snd hm]
    exact ((run_at_height_preserves hr).comp (h.snd.prod (MeasurePreserving.id volume))).map_eq
  · have ha : Measurable ((unitSuspension V).prodAct R g) :=
      ((unitSuspension V).preserves g).measurable.prodMap (R.preserves g).measurable
    refine ⟨ha,?_⟩
    rw [liftedLaw,Measure.map_map ha hm,← intertwines h,
      ← Measure.map_map hm ((unitSuspension h.system).preserves g).measurable]
    exact congrArg (fun ν ↦ ν.map (twist R)) ((unitSuspension h.system).preserves g).map_eq

def projected (hr : Joint R) :
    FactorMap (unitSuspension h.system) (liftedJoining h hr).system where
  toFun := twist R
  preserves := ⟨twist_measurable hr,rfl⟩
  equivariant := intertwines h

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentKernel -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    {R : Mixing.System (Multiplicative ℝ) Z}

theorem kernel_unique (ν : Measure X) [IsProbabilityMeasure ν]
    (K L : Kernel X Z) [IsMarkovKernel K] [IsMarkovKernel L]
    (he : ν ⊗ₘ K = ν ⊗ₘ L) : ∀ᵐ x ∂ν, K x = L x := by
  let ρ := ν ⊗ₘ K
  have hf : ρ.fst = ν := Measure.fst_compProd _ _
  have h₁ := eq_condKernel_of_measure_eq_compProd (ρ := ρ) K (by rw [hf])
  have h₂ := eq_condKernel_of_measure_eq_compProd (ρ := ρ) L (by rw [hf]; exact he)
  rw [hf] at h₁ h₂
  filter_upwards [h₁,h₂] with x hx hx' using hx.trans hx'.symm

variable (hr : Joint R) (ν : Measure X) [IsProbabilityMeasure ν]
    (K : Kernel X Z) [IsMarkovKernel K]

include hr in
/-- If the suspended distribution factors, the original one factors.
The backward shift of each conditional law removes the height. -/
theorem product_descends
    (hp : liftedLaw R (ν ⊗ₘ K) = (ν.prod volume).prod R.measure) :
    ν ⊗ₘ K = ν.prod R.measure := by
  rw [lift_disintegration K hr,← Measure.compProd_const (ν := R.measure)] at hp
  have he := kernel_unique _ _ _ hp
  rw [← Measure.compProd_const]
  refine Measure.compProd_congr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  obtain ⟨u,hu⟩ := hx.exists
  change (K x).map (run R (rep u)) = R.measure at hu
  have hh := congrArg (fun m : Measure Z ↦ m.map (run R (-(rep u)))) hu
  have hi : run R (-(rep u)) ∘ run R (rep u) = id := by
    funext z
    rw [Function.comp_apply,← run_add,neg_add_cancel,run_zero,id_eq]
  simp only [Measure.map_map (run_preserves R _).measurable (run_preserves R _).measurable,
    hi,Measure.map_id,(run_preserves R _).map_eq] at hh
  exact hh

omit [Nonempty Z] [IsProbabilityMeasure ν] [IsMarkovKernel K] in
theorem finite_descends
    (h : ∀ᵐ p ∂ν.prod (volume : Measure T), ∃ c : Finset Z,
      ∀ᵐ z ∂(K p.1).map (run R (rep p.2)), z ∈ c) :
    ∀ᵐ x ∂ν, ∃ c : Finset Z, ∀ᵐ z ∂K x, z ∈ c := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  obtain ⟨u,c,hc⟩ := hx.exists
  let e := asEquiv R (rep u)
  refine ⟨c.map e.symm.toEquiv.toEmbedding,?_⟩
  have hh : ∀ᵐ z ∂K x, e z ∈ c := by
    exact (ae_map_iff (run_preserves R _).measurable.aemeasurable
      (c.finite_toSet.measurableSet)).mp hc
  filter_upwards [hh] with z hz
  exact Finset.mem_map.mpr ⟨e z,hz,e.symm_apply_apply z⟩

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentTimeOne -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {V : Mixing.System (Multiplicative ℤ) X} {R : Mixing.System (Multiplicative ℝ) Z}
    {μ : Measure (X × Z)} (h : IsJoining V (timeMap R 1) μ)

theorem lifted_ergodic (hr : Joint R) (he : h.system.IsErgodic) :
    (liftedJoining h hr).system.IsErgodic :=
  ergodic_factor (projected h hr) (ergodic h.system he)

variable [StandardBorelSpace X] [StandardBorelSpace Z] [Nonempty X] [Nonempty Z]

/-- The actual conditional second kernel over a suspended point
is almost surely the original conditional kernel moved by its height. -/
theorem lifted_conditionals (hr : Joint R) :
    ∀ᵐ p ∂(unitSuspension V).measure, (liftedJoining h hr).conditionalSecond p =
      (h.conditionalSecond p.1).map (run R (rep p.2)) := by
  have hd : (unitSuspension V).measure ⊗ₘ (liftedJoining h hr).conditionalSecond =
      (unitSuspension V).measure ⊗ₘ movedKernel h.conditionalSecond hr := by
    rw [(liftedJoining h hr).compProd_conditionalSecond]
    change liftedLaw R μ = (V.measure.prod volume) ⊗ₘ _
    rw [← lift_disintegration h.conditionalSecond hr,h.compProd_conditionalSecond]
  exact kernel_unique _ _ _ hd

include h in
theorem lifted_nonproduct (hr : Joint R) (hne : μ ≠ V.measure.prod (timeMap R 1).measure) :
    liftedLaw R μ ≠ (unitSuspension V).measure.prod R.measure := by
  intro hp
  apply hne
  rw [← h.compProd_conditionalSecond]
  apply product_descends hr
  rw [h.compProd_conditionalSecond]
  exact hp

/-- Finite extension joining property of an individual time-one
joining deduced solely from that of the flow against the corresponding
unit suspension. The joining partner need not have a product space. -/
theorem time_one (hr : Joint R)
    (hfe : Components.FiniteExtensionAlternative R (unitSuspension V))
    (hv : V.IsErgodic) (he : h.system.IsErgodic)
    (hne : μ ≠ V.measure.prod (timeMap R 1).measure) :
    ∀ᵐ x ∂V.measure, ∃ c : Finset Z, ∀ᵐ z ∂h.conditionalSecond x, z ∈ c := by
  have hf := hfe (ergodic V hv) _ (liftedJoining h hr) (lifted_ergodic h hr he)
    (lifted_nonproduct h hr hne)
  apply finite_descends (R := R)
  filter_upwards [hf,lifted_conditionals h hr] with p hp hp'
  rwa [← hp']

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

theorem time_one_alternative (hr : Joint R)
    (W : Mixing.System (Multiplicative ℤ) (X × Y))
    (hfe : Components.FiniteExtensionAlternative R (unitSuspension W)) :
    Components.FiniteExtensionAlternative (timeMap R 1) W :=
  fun hv _ j he hn ↦ time_one j hr hfe hv he hn

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentMultiplier -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


universe u
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {R : Mixing.System (Multiplicative ℝ) Z}

/-- The bounded-type argument needs the flow's finite-extension
alternative only against unit suspensions. This deduction uses no
bound on shear. The time-one map need only be ergodic. -/
theorem multipliers (hr : Joint R) (he : (timeMap R 1).IsErgodic)
    (hn : ∀ a : ℝ, 0 < a → ¬ PartiallyRigidFlow R a)
    (hfe : ∀ {W : Type u} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
      (V : Mixing.System (Multiplicative ℤ) W),
        Components.FiniteExtensionAlternative R (unitSuspension V))
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (U : Mixing.System (Multiplicative ℤ) X) (hp : PR U) :
    Family.Multiplies U (timeMap R 1) := by
  intro Y mY sY T hd η hj
  have : Nonempty X := ⟨(Eventually.of_forall
    (f := ae U.measure) (fun _ ↦ True.intro)).exists.choose⟩
  have : Nonempty Y := ⟨(Eventually.of_forall
    (f := ae T.measure) (fun _ ↦ True.intro)).exists.choose⟩
  have : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  obtain ⟨b,hb,hp⟩ := hp
  apply Components.proposition5_11 he _ _ hb hp hd hj
  · exact fun a ha h ↦ hn a ha (real_partial_of_time_map one_ne_zero h)
  · exact fun V ↦ time_one_alternative hr V (hfe V)

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentSkew -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


open scoped symmDiff

def skew (a : ℝ) (w : T × T) : T × T :=
  (rot a w.1,w.2 - (roof w.1:T))

abbrev torus : Measure (T × T) := (volume : Measure T).prod volume

theorem skew_preserves (a : ℝ) : MeasurePreserving (skew a) torus torus := by
  let f := fun x y : T ↦ y - (roof x:T)
  have hm : Measurable (Function.uncurry f) :=
    measurable_snd.sub (((AddCircle.continuous_mk' 1).measurable.comp
      roof_measurable).comp measurable_fst)
  exact (rot_preserving (a:T)).skew_product (g := f) hm
    (Eventually.of_forall fun x ↦ (measurePreserving_sub_right volume (roof x:T)).map_eq)

theorem skew_step (a : ℝ) (w : T × T) (h u : T) :
    skew a (w + (h,u+h)) = skew a w + (h,u) := by
  have he (x : T) : (roof x:T) = ((1/2:ℝ):T) + x := by
    rw [roof,AddCircle.coe_add,coe_rep]
  simp only [skew,rot,Prod.fst_add,Prod.snd_add,he,Prod.mk_add_mk]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

def shift (w : T × T) : C(T × T,T × T) :=
  ⟨(· + w),continuous_id.add continuous_const⟩

theorem shift_preserves (w : T × T) : MeasurePreserving (shift w) torus torus :=
  (rot_preserving w.1).prod (rot_preserving w.2)

def gap (E : Set (T × T)) (w : T × T) := torus ((shift w ⁻¹' E) ∆ E)

variable {a : ℝ} {E : Set (T × T)}

theorem gap_shift (hE : MeasurableSet E) (hi : skew a ⁻¹' E = E)
    (h v : T) : gap E (h,v+h) = gap E (h,v) := by
  have he : shift (h,v+h) ⁻¹' E = skew a ⁻¹' (shift (h,v) ⁻¹' E) := by
    nth_rw 1 [← hi]
    rw [← preimage_comp,← preimage_comp]
    exact congrArg (fun f ↦ f ⁻¹' E) (show skew a ∘ shift (h,v+h) = shift (h,v) ∘ skew a
      from funext fun w ↦ skew_step a w h v)
  have hm := ((shift_preserves (h,v)).measurable hE).symmDiff hE
  unfold gap
  rw [← (skew_preserves a).measure_preimage hm.nullMeasurableSet,
    preimage_symmDiff,hi,he]

theorem gap_multiples (hE : MeasurableSet E) (hi : skew a ⁻¹' E = E)
    (h : T) (n : ℕ) : gap E (h,n • h) = gap E (h,0) := by
  induction n with
  | zero => rw [zero_smul]
  | succ n ih => rw [succ_nsmul,gap_shift hE hi,ih]

theorem gap_zero (hE : MeasurableSet E) : Tendsto (gap E) (𝓝 0) (𝓝 0) := by
  have hc : Continuous shift := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  have h := tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto 0)
    (Eventually.of_forall shift_preserves) (shift_preserves 0) hE.nullMeasurableSet
    (measure_ne_top _ _)
  have he : shift 0 ⁻¹' E = E := by ext w; simp [shift]
  simp only [he] at h
  exact h

theorem gap_add (hE : MeasurableSet E) (w z : T × T) :
    gap E (w+z) ≤ gap E w + gap E z := by
  have hm := ((shift_preserves w).measurable hE).symmDiff hE
  have he : shift (w+z) ⁻¹' E = shift z ⁻¹' (shift w ⁻¹' E) := by
    rw [← preimage_comp]
    exact congrArg (fun f ↦ f ⁻¹' E) (show ⇑(shift (w+z)) = shift w ∘ shift z
      from funext fun x ↦ show x+(w+z) = x+z+w by abel)
  unfold gap
  rw [he,← (shift_preserves z).measure_preimage hm.nullMeasurableSet,preimage_symmDiff]
  exact measure_symmDiff_le _ _ _

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentVertical -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


open scoped symmDiff

/-- Integer iterates of the skew map turn the horizontal displacement
s/n into a vertical displacement s. Horizontal errors vanish by
continuity of translations in measure. -/
theorem vertical {a : ℝ} {E : Set (T × T)} (hE : MeasurableSet E)
    (hi : skew a ⁻¹' E = E) (s : ℝ) :
    shift (0,(s:T)) ⁻¹' E =ᵐ[torus] E := by
  let h := fun n : ℕ ↦ ((s / (n:ℝ):ℝ):T)
  have hh : Tendsto h atTop (𝓝 0) := by
    have hd : Tendsto (fun n : ℕ ↦ s / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [AddCircle.coe_zero] using!
      ((AddCircle.continuous_mk' 1).tendsto _).comp hd
  have hp : Tendsto (fun n ↦ (h n,(0:T))) atTop (𝓝 0) :=
    hh.prodMk_nhds tendsto_const_nhds
  have hn : Tendsto (fun n ↦ (-h n,(0:T))) atTop (𝓝 0) :=
    (show Tendsto (fun n ↦ -h n) atTop (𝓝 0) by simpa using hh.neg).prodMk_nhds
      tendsto_const_nhds
  have hl := ((gap_zero hE).comp hp).add ((gap_zero hE).comp hn)
  rw [add_zero] at hl
  rw [← measure_symmDiff_eq_zero_iff]
  apply nonpos_iff_eq_zero.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hl ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : n • h n = (s:T) := by
    unfold h
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  have hd : (h n,n • h n) + (-h n,(0:T)) = (0,(s:T)) := by simp [he]
  change gap E (0,(s:T)) ≤ gap E (h n,0) + gap E (-h n,0)
  rw [← hd,← gap_multiples hE hi (h n) n]
  exact gap_add hE _ _

end LightMixing.Flow.Descent
end
end

/-! ## LightMixing.ExamplesDescentLinear -/

section
noncomputable section
namespace LightMixing.Flow.Descent
open Mixing MeasureTheory ProbabilityTheory Set Filter Multiplicative
open scoped ENNReal Topology ProbabilityTheory
open LightMixing.Exchange LightMixing.Flow.LinearRoof


variable {Z : Type*} [MeasurableSpace Z] {R : Mixing.System (Multiplicative ℝ) Z}
    {a : ℝ} (S : Suspension R volume (rot a) roof)
    {A : Set Z} (ha : ∀ k : ℤ, ∀ z, run R (k:ℝ) z ∈ A ↔ z ∈ A)

def coded (A : Set Z) := {p : T × T | run R (rep p.2) (S.base p.1) ∈ A}

theorem measurable_coded (hA : MeasurableSet A) : MeasurableSet (coded S A) := by
  have hm : Measurable (Function.uncurry (run R)) := S.joint
  exact hA.preimage (hm.comp ((rep_measurable.comp measurable_snd).prodMk
    (S.base_measurable.comp measurable_fst)))

include ha

theorem coded_iff (x : T) (t : ℝ) :
    (x,(t:T)) ∈ coded S A ↔ run R t (S.base x) ∈ A := by
  change run R (rep (t:T)) (S.base x) ∈ A ↔ _
  rw [rep_coe,← ha ⌊t⌋,← run_add,add_comm,Int.fract_add_floor]

theorem coded_invariant : skew a ⁻¹' coded S A = coded S A := by
  ext p
  change (rot a p.1,p.2 - (roof p.1:T)) ∈ coded S A ↔ p ∈ coded S A
  have he : p.2 - (roof p.1:T) = ((rep p.2 - roof p.1:ℝ):T) := by
    rw [AddCircle.coe_sub,coe_rep]
  rw [he,coded_iff S ha,← S.cross,← run_add,sub_add_cancel]
  rfl

theorem chart_coded (s : ℝ) (z : Z) :
    shift (0,(s:T)) (chart S z) ∈ coded S A ↔ run R s z ∈ A := by
  change ((S.chart z).1 + 0,((S.chart z).2:T)+(s:T)) ∈ coded S A ↔ _
  rw [add_zero,← AddCircle.coe_add,coded_iff S ha,add_comm,run_add,S.chart_inverse]

include S in
theorem invariant_flow (hA : MeasurableSet A) (s : ℝ) :
    run R s ⁻¹' A =ᵐ[R.measure] A := by
  have hm := measurable_coded S hA
  let P := fun w : T × T ↦ shift (0,(s:T)) w ∈ coded S A ↔ w ∈ coded S A
  have hp : MeasurableSet {w | P w} := ((shift_preserves (0,(s:T))).measurable hm).iff hm
  have hh : ∀ᵐ w ∂torus, P w :=
    (vertical hm (coded_invariant S ha) s).mono fun _ h ↦ iff_of_eq h
  filter_upwards [ae_chart S hp hh] with z hz
  have h0 : chart S z ∈ coded S A ↔ z ∈ A := by
    have h := chart_coded S ha 0 z
    rw [run_zero,AddCircle.coe_zero,show ((0,0) : T × T) = 0 from rfl] at h
    change chart S z + 0 ∈ coded S A ↔ _ at h
    rwa [add_zero] at h
  exact propext ((chart_coded S ha s z).symm.trans (Iff.trans hz h0))

omit ha

include S in
/-- An independent proof of ergodicity of the time-one map for the
linear roof. It uses the skew translation induced by a time-one invariant
event on the two-torus, without a shear estimate on limiting joinings. -/
theorem ergodic_time_one (hi : Irrational a) : (timeMap R 1).IsErgodic := by
  intro D hD hd
  obtain ⟨A,hA,he,ha⟩ := strict_integer hD hd
  have hc : EventuallyEmptyOrUniv A (ae R.measure) :=
    S.ergodic (rot_ergodic hi) _ hA (fun g ↦ invariant_flow S ha hA g.toAdd)
  rw [eventuallyEmptyOrUniv_iff] at hc ⊢
  rcases hc with h|h
  · left
    filter_upwards [he,h] with z hz hz' using (iff_of_eq hz).mp hz'
  · right
    filter_upwards [he,h] with z hz hz' using fun h' ↦ hz' ((iff_of_eq hz).mpr h')

universe u

local instance : Nonempty Model.Space := ⟨Model.basePoint 0⟩

/-- Alternative argument for the concrete time-one transformation.
The two additional flow hypotheses are the cited external inputs. -/
theorem linear_multiplier (hi : Irrational a)
    (hn : ∀ b : ℝ, 0 < b → ¬ PartiallyRigidFlow (Model.action a) b)
    (hfe : ∀ {W : Type u} [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
      (V : Mixing.System (Multiplicative ℤ) W),
        Components.FiniteExtensionAlternative (Model.action a) (unitSuspension V))
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (U : Mixing.System (Multiplicative ℤ) X) (hp : PR U) :
    Family.Multiplies U (Model.Z a) :=
  multipliers (Model.suspension a).joint (ergodic_time_one (Model.suspension a) hi) hn hfe U hp

end LightMixing.Flow.Descent
end
end
