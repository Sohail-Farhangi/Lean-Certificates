module
public import Szemeredi.GraphConjugate
public import Szemeredi.GraphPhysical

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Exterior symmetries preserve the smallest stationary factor -/
attribute [local instance] Ultrafilter.semigroup
namespace Presentation

variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y] (P : Presentation M G X J Y R)

structure Exterior where
  perm : M →ₙ* M
  time : ∀ s, P.time (perm s) = P.time s
  faceMap : J → Y → Y
  preserve : ∀ j, MeasurePreserving (faceMap j) (P.maps.marg j : Measure Y)
    (P.maps.marg j : Measure Y)
  reference : MeasurePreserving (fun z j => faceMap j (z j)) (P.ref : Measure (Cell J Y))
    (P.ref : Measure (Cell J Y))
  witness : MeasurePreserving (fun z j => faceMap j (z j)) (P.wit : Measure (Cell J Y))
    (P.wit : Measure (Cell J Y))
  intertwine : ∀ s j y, faceMap j (P.maps.act s j y) = P.maps.act (perm s) j (faceMap j y)
  physical : X → X
  meas : Measurable physical
  equiv : ∀ i, ∀ᵐ y ∂(P.maps.marg (P.face i) : Measure Y),
    P.row i (faceMap (P.face i) y) = physical (P.row i y)
  commute : ∀ i g x, P.move i g (physical x) = physical (P.move i g x)

namespace Exterior
variable {P} (E : Exterior P)

def transform (z : Cell J Y) (j : J) := E.faceMap j (z j)

theorem discrepancy (s : M) (i : R) {A : Set X} (ha : MeasurableSet A) :
    P.cost i A (E.perm s) = P.cost i (E.physical ⁻¹' A) s := by
  unfold cost
  rw [← (E.preserve _).measureReal_preimage (P.bad_meas i ha (E.perm s)).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [E.equiv i,(P.maps.mp s _).quasiMeasurePreserving.ae (E.equiv i)] with y h k
  change P.row i (E.faceMap (P.face i) (P.maps.act s (P.face i) y)) =
    E.physical (P.row i (P.maps.act s (P.face i) y)) at k
  simp only [mem_preimage,bad,mem_ofPred_eq,← E.intertwine,E.time,h,k,E.commute]

variable [Fintype J] {p : Ultrafilter G} {q : Ultrafilter M}

theorem stable : ∀ B ∈ P.maps.motion.family, E.transform ⁻¹' B ∈ P.maps.motion.family := by
  rintro _ ⟨A,ha,rfl⟩
  exact ⟨fun j => E.faceMap j ⁻¹' A j,fun j => (ha j).preimage (E.preserve j).measurable,rfl⟩

theorem compat (s : M) (z : Cell J Y) :
    E.transform (P.maps.motion.act s z) = P.maps.motion.act (E.perm s) (E.transform z) :=
  funext fun j => E.intertwine s j _

theorem admissible (hq : q ∈ P.admissible p) : q.map E.perm ∈ P.admissible p := by
  obtain ⟨ht,he,hr,hw⟩ := admissible_iff.mp hq
  refine admissible_iff.mpr ⟨?_,?_,hr.external E.reference E.reference E.stable E.compat,
    hw.external E.witness E.reference E.stable E.compat⟩
  · rw [← ht]
    apply Ultrafilter.coe_inj.mp
    rw [Ultrafilter.coe_map,Ultrafilter.coe_map,Ultrafilter.coe_map,Filter.map_map]
    exact congrArg (fun f => Filter.map f (q : Filter M)) (funext E.time)
  · intro i A ha
    rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def]
    simp_rw [E.discrepancy _ i ha]
    exact he i _ (ha.preimage E.meas)

variable [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
  [CompactSpace Y]

theorem preserves (hq : q ∈ P.admissible p)
    (hmin : ∀ x : Hilb P.ref, (P.kernel hq).op x = x ↔
      ∀ a, ∀ ha : a ∈ P.admissible p, a*a = a → (P.kernel ha).op x = x)
    (x : Hilb P.ref) (hx : (P.kernel hq).op x = x) :
    (P.kernel hq).op (pull E.reference x) = pull E.reference x := by
  apply (hmin _).mpr
  intro a ha he
  have hi := (P.maps.proper P.href).intertwine (admissible_iff.mp ha).2.2.1
    (admissible_iff.mp (E.admissible ha)).2.2.1 E.reference E.stable E.compat
  have eq : pull E.reference ((P.kernel (E.admissible ha)).op x) =
      (P.kernel ha).op (pull E.reference x) := DFunLike.congr_fun hi x
  rw [← eq,(hmin x).mp hx _ (E.admissible ha) (map_idem he E.perm)]

end Exterior
end Presentation

theorem Joining.fixed_mark {X : Type*} [MeasurableSpace X] {μ : ProbabilityMeasure X}
    (D : Joining μ μ) {A : Set X} (ha : MeasurableSet A) :
    D.op (mark μ ha) = mark μ ha ↔ MeasurableSet[D.factor] A := by
  rw [Joining.fixed_ae]
  have h : (mark μ ha : X → ℝ) =ᵐ[(μ : Measure X)] A.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hl := D.input.quasiMeasurePreserving.ae_eq_comp h
  have hr := D.output.quasiMeasurePreserving.ae_eq_comp h
  constructor
  · intro he
    refine ⟨ha,?_⟩
    filter_upwards [hl.symm.trans (he.trans hr)] with z hz
    by_cases h₁ : z.1 ∈ A <;> by_cases h₂ : z.2 ∈ A <;>
      simp [Set.indicator,h₁,h₂] at hz ⊢
  · intro he
    refine hl.trans (EventuallyEq.trans ?_ hr.symm)
    filter_upwards [(show D.agreed A from he).2] with z hz
    by_cases h₁ : z.1 ∈ A <;> simp [Set.indicator,h₁,← hz]

namespace Presentation
variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [CompactSpace Y] {P : Presentation M G X J Y R}
    {p : Ultrafilter G} {q : Ultrafilter M}

theorem Exterior.invariant (E : Exterior P) (hq : q ∈ P.admissible p)
    (hmin : ∀ x : Hilb P.ref, (P.kernel hq).op x = x ↔
      ∀ a, ∀ ha : a ∈ P.admissible p, a*a = a → (P.kernel ha).op x = x) :
    Measurable[(P.kernel hq).factor, (P.kernel hq).factor] E.transform := by
  intro A ha
  have hb := (P.kernel hq).factor_le A ha
  have hs := E.preserves hq hmin _ (((P.kernel hq).fixed_mark hb).mpr ha)
  rw [pull_mark, (P.kernel hq).fixed_mark] at hs
  exact hs

end Presentation
end Szemeredi.Graph
