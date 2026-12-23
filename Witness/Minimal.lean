module
public import Witness.Concepts
public import Witness.UniqueSkew
/-! A proper orbit closure would support a second invariant probability. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {T : Dyn X}

theorem minimal_of_unique [T.measure.IsOpenPosMeasure] (h : UniqueLaw T)
    (hc : Continuous (T.act step)) : AllOrbits T := by
  intro x
  let D := range fun g => T.act g x
  have hd : MapsTo (T.act step) D D := by
    rintro _ ⟨g,rfl⟩
    exact ⟨step*g,congrFun (T.act_mul step g) x⟩
  have hn : (closure D).Nonempty := ⟨T.act 1 x,subset_closure ⟨1,rfl⟩⟩
  obtain ⟨ν,hm,_,hp,hs⟩ := exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
    isClosed_closure.isCompact hn hc.continuousOn (hd.closure hc) hc.measurable
  rw [h ν hp hm,Measure.support_eq_univ] at hs
  exact fun y => hs (mem_univ y)

theorem rotor_continuous (a b : C1) (g : C(C1,ℝ)) :
    Continuous ((rotor a b g).act step) := by
  rw [funext (rotor_step a b g)]
  fun_prop

theorem rotor_minimal {a b : C1} {g : C(C1,ℝ)}
    (h : UniqueLaw (rotor a b g)) : AllOrbits (rotor a b g) := by
  have hm : (rotor a b g).measure.IsOpenPosMeasure :=
    inferInstanceAs area.IsOpenPosMeasure
  exact minimal_of_unique h (rotor_continuous _ _ _)
end Witness.Torus
