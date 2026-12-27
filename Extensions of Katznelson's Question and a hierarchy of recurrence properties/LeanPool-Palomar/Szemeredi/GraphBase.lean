module
public import Szemeredi.GraphLevel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The initial level with a single identity row -/

namespace Suffix
variable {k : ℕ} (μ : ProbabilityMeasure (ShiftSpace k))

def start (x : ShiftSpace k) : Cell (Face 1) (ShiftSpace k) := fun _ => x

theorem start_meas : Measurable (start (k := k)) :=
  measurable_pi_iff.mpr fun _ => measurable_id

theorem start_mp (j : Face 1) : MeasurePreserving (fun z => z j)
    (μ.map start : Measure (Cell (Face 1) (ShiftSpace k))) (μ : Measure (ShiftSpace k)) := by
  refine ⟨measurable_pi_apply _,?_⟩
  change ((μ : Measure (ShiftSpace k)).map start).map _ = _
  rw [Measure.map_map (measurable_pi_apply _) start_meas]
  exact Measure.map_id

def basic : DiagramAt k 1 (ShiftSpace k) where
  marg _ := μ
  ref := μ.map start
  wit := μ.map start
  href := start_mp μ
  hwit := start_mp μ
  face := opposite
  row _ := id
  meas _ := measurable_id

theorem face_empty (i : Face 1) : i.val = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  exact i.property (Finset.eq_univ_of_forall fun t => (Subsingleton.elim r t) ▸ hr)

theorem face_single (i j : Face 1) : i = j :=
  Subtype.ext ((face_empty i).trans (face_empty j).symm)

theorem basic_hierarchy : Hierarchy (basic μ).ref (basic μ).wit := by
  refine ⟨fun j => ?_,fun j i _ => ?_,fun _ => rfl⟩
  · rw [show {i | ¬ j ≤ i} = Iio j by
      ext i
      rw [face_single i j]
      simp]
    exact fun _ _ => EventuallyEq.rfl
  · rw [face_single i j]
    exact ⟨id,measurable_id,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

def basic_diagonal : (basic μ).Diagonal μ where
  x z := z (opposite 0)
  mp := start_mp μ _
  equal := Eventually.of_forall fun z i => congrArg z (face_single (opposite i) (opposite 0))

variable {μ} (hi : ShiftInvariant μ) (a : ℕ)

def basic_rep (hi : ShiftInvariant μ) (a : ℕ) : Axes k →* (basic μ).Maps where
  toFun h _ := ⟨_,hi (cut k a h)⟩
  map_one' := by
    funext j
    apply Endo.ext
    intro y
    change symShift (cut k a 1) y = y
    rw [map_one,shift_one]
  map_mul' b c := by
    funext j
    apply Endo.ext
    intro y
    change symShift (cut k a (b*c)) y = symShift (cut k a b) (symShift (cut k a c) y)
    rw [map_mul,shift_mul]

theorem basic_preserves (h : Axes k) :
    MeasurePreserving ((basic μ).applyMaps (basic_rep hi a h))
      ((basic μ).ref : Measure _) ((basic μ).ref : Measure _) := by
  have hm : Measurable ((basic μ).applyMaps (basic_rep hi a h)) :=
    measurable_pi_iff.mpr fun j => (basic_rep hi a h j).mp.measurable.comp (measurable_pi_apply _)
  refine ⟨hm,?_⟩
  change ((μ : Measure (ShiftSpace k)).map start).map _ = (μ : Measure (ShiftSpace k)).map start
  rw [Measure.map_map hm start_meas]
  have he := (hi (cut k a h)).map_eq
  calc
    _ = ((μ : Measure (ShiftSpace k)).map (symShift (cut k a h))).map start := by
      rw [Measure.map_map start_meas (continuous_symShift _).measurable]
      rfl
    _ = _ := by rw [he]

def initial (hi : ShiftInvariant μ) (a : ℕ) : Level (basic μ) μ a where
  geometry := rfl
  hierarchy := basic_hierarchy μ
  diagonal := basic_diagonal μ
  exterior := ⟨basic_rep hi a,basic_preserves hi a,basic_preserves hi a,
    fun _ _ => Eventually.of_forall fun _ => rfl⟩

theorem first_valid (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) (a : ℕ) :
    valid (basic μ) p a 0 := by
  let t (g : Gamma) : (basic μ).Times Gamma := (g,1)
  let P := (basic μ).present (motion k 1 a 0)
  have ht : P.maps.motion.Sends P.ref P.ref (p.map t) := by
    intro B _
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    exact tendsto_const_nhds
  refine ⟨p.map t,Presentation.admissible_iff.mpr ⟨?_,?_,ht,ht⟩⟩
  · apply Ultrafilter.coe_inj.mp
    rw [Ultrafilter.coe_map,Ultrafilter.coe_map,Filter.map_map]
    exact Filter.map_id
  · intro i A _
    rw [Ultrafilter.coe_map,tendsto_map'_iff]
    have he (g : Gamma) : P.bad i A (t g) = ∅ := by
      ext y
      change (¬ (y ∈ A ↔ symShift (active k a (i.val+0) g) y ∈ A)) ↔ _
      simp [active_zero,shift_one]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun g => by
      change 0 = P.cost i A (t g)
      rw [Presentation.cost,he,measureReal_empty])

end Suffix
end Szemeredi.Graph
