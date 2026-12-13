module
public import Szemeredi.GraphRows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Physical laws from admissibility -/
attribute [local instance] Ultrafilter.semigroup
variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G] [MeasurableSpace X]
    [MeasurableSpace Y]

namespace Presentation
variable (P : Presentation M G X J Y R)

def read (i : R) (z : Cell J Y) := P.row i (z (P.face i))

def event (A : R → Set X) : Set (Cell J Y) := {z | ∀ i, P.read i z ∈ A i}

def actual (A : R → Set X) (g : G) : Set X := {x | ∀ i, P.move i g x ∈ A i}

variable [Fintype R] [Fintype J]

theorem event_box {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) :
    P.event A ∈ P.maps.motion.family := by
  refine ⟨fun j => {y | ∀ i, P.face i = j → P.row i y ∈ A i},?_,?_⟩
  · intro j
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (ha i).preimage (P.meas i)
  · ext z
    exact ⟨fun hz i => hz _ i rfl,fun hz j i e => e ▸ hz i⟩

def mistakes (A : R → Set X) (s : M) :=
  ⋃ i, (fun z : Cell J Y => z (P.face i)) ⁻¹' P.bad i (A i) s

omit [Fintype J] in
theorem mistakes_bound {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) (s : M) :
    (P.wit : Measure (Cell J Y)).real (P.mistakes A s) ≤ ∑ i, P.cost i (A i) s := by
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro i _
  exact ((P.hwit (P.face i)).measureReal_preimage (P.bad_meas i (ha i) s).nullMeasurableSet).le

def realized (A : R → Set X) (g : G) : Set (Cell J Y) :=
  {z | ∀ i, P.move i g (P.read i z) ∈ A i}

theorem compare {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) (s : M) :
    |(P.wit : Measure (Cell J Y)).real (P.realized A (P.time s)) -
      (P.wit : Measure (Cell J Y)).real (P.maps.motion.act s ⁻¹' P.event A)| ≤
      ∑ i, P.cost i (A i) s := by
  let U := P.realized A (P.time s)
  let V := P.maps.motion.act s ⁻¹' P.event A
  let W := P.mistakes A s
  have he (z) (hz : z ∉ W) : z ∈ V ↔ z ∈ U := by
    apply forall_congr'
    intro i
    exact not_not.mp (fun hn => hz (mem_iUnion.mpr ⟨i,hn⟩))
  have h₁ : U ⊆ V ∪ W := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inr hw
    · exact Or.inl ((he z hw).mpr hz)
  have h₂ : V ⊆ U ∪ W := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inr hw
    · exact Or.inl ((he z hw).mp hz)
  have upper := (measureReal_mono (μ := (P.wit : Measure (Cell J Y))) h₁).trans
    (measureReal_union_le _ _)
  have lower := (measureReal_mono (μ := (P.wit : Measure (Cell J Y))) h₂).trans
    (measureReal_union_le _ _)
  apply abs_le.mpr
  have hw := P.mistakes_bound ha s
  dsimp [U,V,W] at upper lower
  constructor <;> linarith

variable {P} {p : Ultrafilter G} {q : Ultrafilter M}

theorem physical {μ : Measure X} {x : Cell J Y → X}
    (hx : MeasurePreserving x (P.wit : Measure (Cell J Y)) μ)
    (hd : ∀ᵐ z ∂(P.wit : Measure (Cell J Y)), ∀ i, P.read i z = x z)
    (hq : q ∈ P.admissible p) {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun g => μ.real (P.actual A g)) (p : Filter G)
      (𝓝 ((P.ref : Measure (Cell J Y)).real (P.event A))) := by
  obtain ⟨ht,he,_,hw⟩ := admissible_iff.mp hq
  have heq (g : G) : μ.real (P.actual A g) =
      (P.wit : Measure (Cell J Y)).real (P.realized A g) := by
    have hm : MeasurableSet (P.actual A g) := by
      rw [actual,ofPred_forall]
      exact MeasurableSet.iInter fun i => (ha i).preimage (P.measurable i g)
    rw [← hx.measureReal_preimage hm.nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [hd] with z hz
    apply propext
    change (∀ i, P.move i g (x z) ∈ A i) ↔ ∀ i, P.move i g (P.read i z) ∈ A i
    simp only [hz]
  have htend : Tendsto (fun s => ∑ i, P.cost i (A i) s) (q : Filter M) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => he i _ (ha i))
  rw [← ht,Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (hw _ (P.event_box ha)) _ (half_pos hε)] with s hs hv
  rw [heq]
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_le
    (add_lt_add (lt_of_le_of_lt ?_ hs) hv) (add_halves ε).le)
  rw [Real.dist_eq]
  exact P.compare ha s

variable [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
  [CompactSpace Y]

def kernel (P : Presentation M G X J Y R) {p : Ultrafilter G} {q : Ultrafilter M}
    (hq : q ∈ P.admissible p) :=
  (P.maps.proper P.href).join (admissible_iff.mp hq).2.2.1

omit [Fintype R] in
theorem choose_minimum (hp : p*p = p) (hn : (P.admissible p).Nonempty) :
    ∃ q, ∃ hq : q ∈ P.admissible p, q*q = q ∧ ∀ x : Hilb P.ref,
      (P.kernel hq).op x = x ↔ ∀ a, ∀ ha : a ∈ P.admissible p, a*a = a →
        (P.kernel ha).op x = x :=
  (P.maps.proper P.href).minimum (P.admissible p) hn (P.tests.closed p)
    (fun _ ha _ hb => P.tests.mul hp ha hb) (fun _ h => (admissible_iff.mp h).2.2.1)

end Presentation
end Szemeredi.Graph
