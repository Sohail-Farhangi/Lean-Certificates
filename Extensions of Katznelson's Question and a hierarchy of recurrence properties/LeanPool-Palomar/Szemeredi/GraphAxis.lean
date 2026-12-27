module
public import Szemeredi.GraphFull

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Prepending an axis by changing the input law -/

namespace Diagram

variable {Y G J X R : Type*} [MeasurableSpace Y] [MeasurableSpace X] [Semigroup G]
    {D : Diagram J Y R X} {V W : Motions G R X}
    {u : G → X → X} (a : ∀ g, D.Symmetry (u g))

def prepend (s : D.Times G) : D.Times G := (s.1,s.2 * (a s.1).a)

theorem cost_prepend (h : ∀ i g x, W.move i g x = V.move i g (u g x))
    (s : D.Times G) (i : R) (A : Set X) (ha : MeasurableSet A) :
    (D.present W).cost i A (prepend a s) = (D.present V).cost i A s := by
  have he := ((a s.1).a (D.face i)).mp.measureReal_preimage
    ((D.present V).bad_meas i ha s).nullMeasurableSet
  refine Eq.trans ?_ he
  unfold Presentation.cost
  apply measureReal_congr
  filter_upwards [(a s.1).equiv i] with y hy
  change (¬ (D.row i (s.2 (D.face i) ((a s.1).a (D.face i) y)) ∈ A ↔
    W.move i s.1 (D.row i y) ∈ A)) =
    (¬ (D.row i (s.2 (D.face i) ((a s.1).a (D.face i) y)) ∈ A ↔
      V.move i s.1 (D.row i ((a s.1).a (D.face i) y)) ∈ A))
  rw [hy,h]

variable [Fintype J] {p : Ultrafilter G} {q : Ultrafilter (D.Times G)}

theorem sends_prepend {ν : ProbabilityMeasure (Cell J Y)}
    (hm : ∀ g, MeasurePreserving (D.applyMaps (a g).a) (ν : Measure (Cell J Y))
      (ν : Measure (Cell J Y))) (hs : (D.faces G).motion.Sends ν D.ref q) :
    (D.faces G).motion.Sends ν D.ref (q.map (prepend a)) := by
  intro B hb
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  refine (hs B hb).congr' (Eventually.of_forall fun s => ?_)
  exact ((hm s.1).measureReal_preimage
    (((D.faces G).motion.gen.meas hb).preimage ((D.faces G).motion.meas s)).nullMeasurableSet).symm

theorem admissible_prepend (h : ∀ i g x, W.move i g x = V.move i g (u g x))
    (hq : q ∈ (D.present V).admissible p) :
    q.map (prepend a) ∈ (D.present W).admissible p := by
  obtain ⟨ht,he,hr,hw⟩ := Presentation.admissible_iff.mp hq
  refine Presentation.admissible_iff.mpr ⟨?_,?_,sends_prepend a (fun g => (a g).ref) hr,
    sends_prepend a (fun g => (a g).wit) hw⟩
  · rw [← ht]
    apply Ultrafilter.coe_inj.mp
    rw [Ultrafilter.coe_map,Ultrafilter.coe_map,Ultrafilter.coe_map,Filter.map_map]
    rfl
  · intro i A ha
    rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def]
    simp_rw [cost_prepend a h _ i _ ha]
    exact he i A ha

end Diagram
end Szemeredi.Graph
