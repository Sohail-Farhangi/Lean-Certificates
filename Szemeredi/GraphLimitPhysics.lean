module
public import Szemeredi.GraphObserved

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Diagram.Experiment
variable {G J Y R X Z I U : Type} [Semigroup G] [Fintype J]
  [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  {D : Diagram J Y R X} {V : Motions G R X} {p : Ultrafilter G}
  {E : D.Experiment V p I Z} [Fintype U]
  {F : Finset (RowIndex R X)} {K : Finset (LawIndex J Y)}
  {C : Recording D F K (U → Bool)}

namespace Batch
variable (H : E.Batch C.code)

def conflict (w : Cell J Z → J → U → Bool) (i : F) : Set (Cell J Z) :=
  {z | ¬ (w z (D.face i.val.1) ∈ C.observe i ↔
    E.read i.val.1 (z (D.face i.val.1)) ∈ i.val.2.val)}

omit [Fintype U] in
theorem no_conflict (i : F) :
    (E.result false : Measure (Cell J Z)).real
      (conflict (C := C) (E := E) (E.samples C.code) i) = 0 := by
  have h : ∀ᵐ z ∂(E.result false : Measure (Cell J Z)),
      E.samples C.code z (D.face i.val.1) ∈ C.observe i ↔
        E.read i.val.1 (z (D.face i.val.1)) ∈ i.val.2.val := by
    filter_upwards [E.physical i.val.1] with z hz
    rw [hz]
    exact Set.ext_iff.mp (C.recorded i) _
  exact congrArg ENNReal.toReal (ae_iff.mp h) |>.trans ENNReal.toReal_zero

theorem test (i : F) (n : ℕ) :
    Test (E.law false) (conflict (C := C) (E := E) (collect (H.f n)) i) :=
  (H.joint false n {a | a (D.face i.val.1) ∈ C.observe i}).mismatch
    (E.available i.val.1 _ i.val.2.property)

theorem error_now (i : F) (n : ℕ) (s : I) :
    dist (C.error V (E.time s) (H.predict (n,s)) i)
      ((E.law false s : Measure (Cell J Z)).real
        (conflict (C := C) (E := E) (collect (H.f n)) i)) ≤
    (D.marg (D.face i.val.1) : Measure Y).real
      {y | ¬ (E.read i.val.1 (E.marks s (D.face i.val.1) y) ∈ i.val.2.val ↔
        V.move i.val.1 (E.time s) (D.row i.val.1 y) ∈ i.val.2.val)} := by
  let W := {y | ¬ (H.predict (n,s) (D.face i.val.1) y ∈ C.observe i ↔
    E.read i.val.1 (E.marks s (D.face i.val.1) y) ∈ i.val.2.val)}
  have hm : MeasurableSet W := by
    have hA := (Set.toFinite (C.observe i)).measurableSet.preimage
      (H.prediction_meas (n,s) (D.face i.val.1))
    have hB := i.val.2.property.preimage
      ((E.read_meas i.val.1).comp (E.meas s (D.face i.val.1)))
    exact (MeasurableSet.iff hA hB).compl
  have he : (E.law false s : Measure (Cell J Z)).real
      (conflict (C := C) (E := E) (collect (H.f n)) i) =
      (D.marg (D.face i.val.1) : Measure Y).real W := by
    rw [← (E.realized false s).measureReal_preimage (H.test i n).measurable.nullMeasurableSet,
        ← (D.href (D.face i.val.1)).measureReal_preimage hm.nullMeasurableSet]
    rfl
  rw [he,Recording.error]
  apply bound_off
  intro y hy
  have hx := not_not.mp hy
  simp only [W,Recording.wrong,mem_ofPred_eq,hx]

theorem physics (i : F) :
    Tendsto (fun a => C.error V (E.time a.2) (H.predict a) i)
      ((atTop : Filter ℕ).curry E.L) (𝓝 0) := by
  apply tendsto_iterated (g := fun n => (E.result false : Measure (Cell J Z)).real
    (conflict (C := C) (E := E) (collect (H.f n)) i))
  · intro n
    have ht := (H.test i n).tendsto (E.tend_law false)
    have he := E.actual i.val.1 _ i.val.2.property
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hp := half_pos hε
    filter_upwards [he.eventually (gt_mem_nhds hp), Metric.tendsto_nhds.mp ht _ hp] with s hs h'
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add ((H.error_now i n s).trans_lt hs) h').trans_eq (add_halves ε))
  · rw [← no_conflict (E := E) (C := C) i]
    refine tends_measure_of_avoid (E.mix_ge false) H.error ?_
    intro n z hz
    have h : collect (H.f n) z = E.samples C.code z := not_not.mp hz
    simp only [conflict,mem_ofPred_eq,h]

end Batch
end Diagram.Experiment
end Szemeredi.Graph
