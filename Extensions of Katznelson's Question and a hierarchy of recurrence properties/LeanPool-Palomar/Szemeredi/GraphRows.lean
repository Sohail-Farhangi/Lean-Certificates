module
public import Szemeredi.GraphFaces
public import Szemeredi.GraphMinimum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Admissibility for an actual family of physical rows

We use discrepancy probabilities of measurable events. This is the
square of the L² discrepancy for indicators. Compatibility of duplicated
subfaces will follow from the limiting joint law of their coordinates.
-/
attribute [local instance] Ultrafilter.semigroup

variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y]

structure Presentation (M G X J Y R : Type*) [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y] where
  maps : FaceAction M J Y
  time : M →ₙ* G
  face : R → J
  row : R → Y → X
  meas : ∀ r, Measurable (row r)
  move : R → G → X → X
  comp : ∀ i g h x, move i (g*h) x = move i g (move i h x)
  measurable : ∀ i g, Measurable (move i g)
  ref : ProbabilityMeasure (Cell J Y)
  wit : ProbabilityMeasure (Cell J Y)
  href : maps.consistent ref
  hwit : maps.consistent wit

namespace Presentation
variable (P : Presentation M G X J Y R)

abbrev Events (X : Type*) [MeasurableSpace X] := {A : Set X // MeasurableSet A}

def bad (i : R) (A : Set X) (s : M) : Set Y :=
  {y | ¬ (P.row i (P.maps.act s (P.face i) y) ∈ A ↔ P.move i (P.time s) (P.row i y) ∈ A)}

def cost (i : R) (A : Set X) (s : M) : ℝ :=
  (P.maps.marg (P.face i) : Measure Y).real (P.bad i A s)

theorem bad_meas (i : R) {A : Set X} (ha : MeasurableSet A) (s : M) :
    MeasurableSet (P.bad i A s) := by
  have h := ha.preimage ((P.meas i).comp (P.maps.mp s (P.face i)).measurable)
  have k := ha.preimage ((P.measurable i (P.time s)).comp (P.meas i))
  have he : P.bad i A s =
      ((P.row i ∘ P.maps.act s (P.face i)) ⁻¹' A \
         (P.move i (P.time s) ∘ P.row i) ⁻¹' A) ∪
      ((P.move i (P.time s) ∘ P.row i) ⁻¹' A \
         (P.row i ∘ P.maps.act s (P.face i)) ⁻¹' A) := by
    ext y
    simp only [bad,mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_preimage,Function.comp_apply]
    tauto
  rw [he]
  exact (h.diff k).union (k.diff h)

theorem triangle (i : R) {A : Set X} (ha : MeasurableSet A) (s t : M) :
    P.cost i A (s*t) ≤ P.cost i A s + P.cost i (P.move i (P.time s) ⁻¹' A) t := by
  have hs : P.bad i A (s*t) ⊆ P.maps.act t (P.face i) ⁻¹' P.bad i A s ∪
      P.bad i (P.move i (P.time s) ⁻¹' A) t := by
    intro y hy
    simp only [bad,mem_ofPred_eq,mem_union,mem_preimage,map_mul,P.comp,P.maps.comp] at hy ⊢
    tauto
  unfold cost
  refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans ?_
  rw [(P.maps.mp t _).measureReal_preimage (P.bad_meas i ha s).nullMeasurableSet]

def law : Bool → ProbabilityMeasure (Cell J Y)
  | false => P.ref
  | true => P.wit

variable [Fintype J]

def tests : Stationary.Tests M G (R × Events X)
    {B : Set (Cell J Y) // B ∈ P.maps.motion.family} Bool where
  time := P.time
  error i := P.cost i.1 i.2.val
  nonneg _ _ := measureReal_nonneg
  triangle i s :=
    ⟨⟨i.1, P.move i.1 (P.time s) ⁻¹' i.2.val,
      i.2.property.preimage (P.measurable _ _)⟩,P.triangle i.1 i.2.property s⟩
  evaluate l B s := (P.law l : Measure (Cell J Y)).real (P.maps.motion.act s ⁻¹' B.val)
  reference := false
  target B := (P.ref : Measure (Cell J Y)).real B.val
  compose B s := by
    refine ⟨⟨P.maps.motion.act s ⁻¹' B.val,P.maps.motion.stable s _ B.property⟩,?_,rfl⟩
    intro l t
    have h : P.maps.motion.act (s*t) ⁻¹' B.val =
        P.maps.motion.act t ⁻¹' (P.maps.motion.act s ⁻¹' B.val) := by
      ext z
      simp only [mem_preimage,P.maps.motion.comp]
    rw [h]

def admissible (p : Ultrafilter G) := P.tests.admissible p

variable {P} {p : Ultrafilter G} {q : Ultrafilter M}

theorem admissible_iff : q ∈ P.admissible p ↔ q.map P.time = p ∧
    (∀ i, ∀ A : Set X, MeasurableSet A →
      Tendsto (P.cost i A) (q : Filter M) (𝓝 0)) ∧
    P.maps.motion.Sends P.ref P.ref q ∧ P.maps.motion.Sends P.wit P.ref q := by
  simp only [admissible,Stationary.Tests.admissible,Set.mem_inter_iff,
    mem_ofPred_eq,mem_iInter,Stationary.atLimit]
  constructor
  · rintro ⟨⟨ht,he⟩,hl⟩
    exact ⟨ht,fun i A ha => he ⟨i,A,ha⟩,fun B hb => hl false ⟨B,hb⟩,fun B hb => hl true ⟨B,hb⟩⟩
  · rintro ⟨ht,he,hr,hw⟩
    refine ⟨⟨ht,fun i => he i.1 i.2.val i.2.property⟩,?_⟩
    intro l B
    cases l
    · exact hr _ B.property
    · exact hw _ B.property

end Presentation
end Szemeredi.Graph
