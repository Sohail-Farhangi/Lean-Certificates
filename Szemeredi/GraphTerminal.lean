module
public import Szemeredi.GraphHierarchy
public import Szemeredi.GraphAxis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # From an admissible physical hierarchy to the actual limiting joining -/
open Seeds

namespace Diagram
variable {X Y J R : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (D : Diagram J Y R X)

def rows (z : Cell J Y) (i : R) := D.row i (z (D.face i))

theorem rows_meas : Measurable D.rows :=
  measurable_pi_iff.mpr fun i => (D.meas i).comp (measurable_pi_apply _)

structure Diagonal (μ : ProbabilityMeasure X) where
  x : Cell J Y → X
  mp : MeasurePreserving x (D.wit : Measure (Cell J Y)) (μ : Measure X)
  equal : ∀ᵐ z ∂(D.wit : Measure (Cell J Y)), ∀ i, D.rows z i = x z

variable {D} {μ : ProbabilityMeasure X}
theorem Diagonal.row_mp (H : D.Diagonal μ) (i : R) :
    MeasurePreserving (D.row i) (D.marg (D.face i) : Measure Y) (μ : Measure X) := by
  refine ⟨D.meas _,?_⟩
  rw [← (D.hwit _).map_eq,Measure.map_map (D.meas _) (D.hwit _).measurable,← H.mp.map_eq]
  exact Measure.map_congr (H.equal.mono fun _ h => h i)

variable {k : ℕ} {ν : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}
    {T : Diagram J Y (Fin (k+1)) (ShiftSpace k)}
    {V : Motions Gamma (Fin (k+1)) (ShiftSpace k)}

theorem tuple_mp (h : ShiftInvariant ν) (g : Gamma) (i : Fin (k+1)) :
    MeasurePreserving (fun z => z i) (tupleLaw ν g : Measure (Rows k)) (ν : Measure _) := by
  refine ⟨measurable_pi_apply _,?_⟩
  change ((ν : Measure _).map (physical k g)).map _ = _
  rw [Measure.map_map (measurable_pi_apply _) (continuous_physical _ _).measurable]
  exact (h (prefixMap i g)).map_eq

theorem tuple_test (h : ShiftInvariant ν) {A : Fin (k+1) → Set (ShiftSpace k)}
    (ha : ∀ i, MeasurableSet (A i)) :
    Test (tupleLaw ν) (Graph.box A) := by
  rw [show Graph.box A = ⋂ i ∈ (Finset.univ : Finset (Fin (k+1))),
      (fun z : Rows k => z i) ⁻¹' A i by ext; simp [Graph.box]]
  exact Test.biInter _ fun i _ => Test.marginal (continuous_apply i) (fun s => tuple_mp h s i)
    (ha i)

theorem final_law [Fintype J] (h : ShiftInvariant ν)
    (H : T.Diagonal ν) (hv : ∀ i g, V.move i g = symShift (prefixMap i g))
    (hn : ((T.present V).admissible p).Nonempty) :
    T.ref.map T.rows = tupleLimit ν p := by
  obtain ⟨q,hq⟩ := hn
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (boxes _ _) boxes_gen.generate boxes_gen.pi ?_
    (by simp)
  rintro _ ⟨A,ha,rfl⟩
  have ht := (tuple_test h ha).tendsto (tendsto_tupleLaw ν p)
  have hu := Presentation.physical H.mp H.equal hq ha
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [ProbabilityMeasure.map_apply' _ T.rows_meas.aemeasurable (tuple_test h ha).measurable]
  refine tendsto_nhds_unique hu (ht.congr' (Eventually.of_forall fun g => ?_))
  have he : (T.present V).actual A g = physical k g ⁻¹' Graph.box A := by
    ext x
    change (∀ i, V.move i g x ∈ A i) ↔ ∀ i, symShift (prefixMap i g) x ∈ A i
    simp only [hv]
  dsimp only
  rw [he]
  exact (show MeasurePreserving (physical k g) (ν : Measure _) (tupleLaw ν g : Measure _) from
    ⟨(continuous_physical k g).measurable,rfl⟩).measureReal_preimage
      (tuple_test h ha).measurable.nullMeasurableSet |>.symm

end Diagram
end Szemeredi.Graph
