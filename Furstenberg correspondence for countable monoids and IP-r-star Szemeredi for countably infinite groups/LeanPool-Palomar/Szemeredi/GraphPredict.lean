module
public import Szemeredi.GraphNames

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Finite predicted names on the two input laws -/

namespace Diagram

variable {X Y R J G : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Semigroup G] [Fintype J] (D : Diagram J Y R X)

def input : Bool → ProbabilityMeasure (Cell J Y)
  | false => D.ref
  | true => D.wit

omit [Fintype J] in
theorem input_mp (l : Bool) (j : J) : MeasurePreserving (fun z => z j)
    (D.input l : Measure (Cell J Y)) (D.marg j : Measure Y) := by
  cases l
  · exact D.href j
  · exact D.hwit j

variable {D} {F : Finset (RowIndex R X)} {K : Finset (LawIndex J Y)}
    {B : Type} [MeasurableSpace B]
    (C : Recording D F K B) (V : Motions G R X)

namespace Recording
def wrong (g : G) (t : J → Y → B) (i : F) : Set Y :=
  {y | ¬ (t (D.face i.val.1) y ∈ C.observe i ↔
    V.move i.val.1 g (D.row i.val.1 y) ∈ i.val.2.val)}

def error (g : G) (t : J → Y → B) (i : F) :=
  (D.marg (D.face i.val.1) : Measure Y).real (C.wrong V g t i)

def testProb (t : J → Y → B) (k : K) : ℝ :=
  (D.input k.val.1 : Measure (Cell J Y)).real (collect t ⁻¹' C.decode k)

structure Simulation (p : Ultrafilter G) where
  Idx : Type
  L : Filter Idx
  ne : L.NeBot
  time : Idx → G
  tend : Tendsto time L (p : Filter G)
  predict : Idx → J → Y → B
  meas : ∀ i j, Measurable (predict i j)
  free : ∀ j, (∀ i, predict i j = C.code j) ∨
    ∀ i, Spare (D.marg j : Measure Y) (predict i j)
  law : ∀ l (A : Set (Cell J B)),
    Tendsto (fun i => (D.input l : Measure (Cell J Y)).real (collect (predict i) ⁻¹' A)) L
      (𝓝 ((D.ref : Measure (Cell J Y)).real (collect C.code ⁻¹' A)))
  physics : ∀ r, Tendsto (fun i => C.error V (time i) (predict i) r) L (𝓝 0)

namespace Simulation
variable {C V} {p : Ultrafilter G} (S : C.Simulation V p)
    [Finite B] [MeasurableSingletonClass B]

omit [Fintype J] [Finite B] in
theorem marginal (j : J) (b : B) :
    Tendsto (fun i => (D.marg j : Measure Y).real (S.predict i j ⁻¹' {b})) S.L
      (𝓝 ((D.marg j : Measure Y).real (C.code j ⁻¹' {b}))) := by
  rw [← (D.href j).measureReal_preimage
    ((measurableSet_singleton b).preimage (C.meas j)).nullMeasurableSet]
  refine (S.law false {z | z j = b}).congr' (Eventually.of_forall fun i => ?_)
  exact (D.href j).measureReal_preimage
    ((measurableSet_singleton b).preimage (S.meas i j)).nullMeasurableSet

variable [StandardBorelSpace Y]

theorem replace_all {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in S.L, ∃ a : D.Maps, ∀ j,
      (D.marg j : Measure Y).real {y | S.predict i j y ≠ C.code j (a j y)} ≤ ε := by
  classical
  have hj (j : J) : ∀ᶠ i in S.L, ∃ a : Endo (D.marg j),
      (D.marg j : Measure Y).real {y | S.predict i j y ≠ C.code j (a y)} ≤ ε := by
    rcases S.free j with h|h
    · exact Eventually.of_forall fun i => ⟨1,by simp [(h i),hε.le]⟩
    · exact correct_eventually _ (fun i => S.meas i j) (C.meas j) h (S.marginal j) hε
  filter_upwards [eventually_all.mpr hj] with i hi
  choose a ha using hi
  exact ⟨a,ha⟩

end Simulation
end Recording
end Diagram
end Szemeredi.Graph
