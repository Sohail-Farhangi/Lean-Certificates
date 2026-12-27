module

public import Szemeredi.MomentsVersions
public import Szemeredi.MomentsCommon
public import Szemeredi.ArrayGrow

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {I : Type} [Fintype I]

attribute [local instance] Ultrafilter.mul

open Szemeredi.Seeds.Grid (Noise noise Full Source gridRef grow grow_meas grow_apply grow_elevate
  elevate onlyA onlyA_iff active node_wf child child_lt reindex reindex_val)
open Szemeredi.Graph.Hierarchy (Keys)
open Sections (block Local)

variable {K : Keys ρ} {A : Finset (Node d)}


/-! ## Replicated distinguished indices are even

An auxiliary node contains an odd index. The old grid restricted to even
nodes supplies the distinguished variables when extending by fresh uniforms. -/

def baseGrid (y : Full d X) : Full d X := y ∘ elevate

theorem baseGrid_meas : Measurable (baseGrid (d := d) (X := X)) :=
  Measurable.of_eval fun i => measurable_pi_apply (elevate i)

theorem baseGrid_grow (K : Keys ρ) (z : Source d X) : baseGrid (grow K z) = z.1 :=
  funext fun j => grow_elevate K z j

def evenPart (A : Finset (Node d)) : Finset (Node d) := by
  classical
  exact A.filter onlyA

theorem mem_evenPart {j : Node d} : j ∈ evenPart A ↔ j ∈ A ∧ onlyA j := by
  classical
  exact Finset.mem_filter

theorem evenPart_lower (h : IsLowerSet (A : Set (Node d))) :
    IsLowerSet (evenPart A : Set (Node d)) := by
  intro i j hj hi
  obtain ⟨ha,he⟩ := mem_evenPart.mp hi
  exact mem_evenPart.mpr ⟨h hj ha,(onlyA_iff j).mpr (fun a n hn =>
    (onlyA_iff i).mp he a n (hj a n hn))⟩

theorem evenPart_sub (A : Finset (Node d)) : evenPart A ⊆ A :=
  fun _ h => (mem_evenPart.mp h).1

theorem evenPart_info (X : Type) [MeasurableSpace X] (A : Finset (Node d)) :
    field X (evenPart A : Set (Node d)) ≤ observed (baseGrid (X := X) (d := d)) := by
  rw [show observed (baseGrid (X := X) (d := d)) = field X (range elevate) from
    (field_range X elevate).symm]
  exact field_mono (fun j hj => ⟨active j,(mem_evenPart.mp hj).2⟩)

theorem support_elevate (j : Node d) : support (elevate j) = support j := by
  refine Subtype.ext (Finset.ext fun i => ?_)
  cases he : j.val i <;> simp [elevate,he]

def redrawGrid (K : Keys ρ) (z : Source d X) : Full d X :=
  grow K (baseGrid z.1,z.2)

theorem redrawGrid_node (K : Keys ρ) {E : Set (Node d)} (hl : IsLowerSet E)
    (ha : E ⊆ (A : Set (Node d))) {u : Node d} (hu : u ∈ E) :
    Measurable[(field X (E ∩ (evenPart A : Set (Node d)))).prod inferInstance]
      (fun z => redrawGrid K z u) := by
  let _ : MeasurableSpace (Full d X) := field X (E ∩ (evenPart A : Set (Node d)))
  induction u using (node_wf d).induction with
  | h u ih =>
    by_cases he : onlyA u
    · have he' : (fun z => redrawGrid K z u) = fun z : Source d X => z.1 u := by
        funext z
        rw [redrawGrid,grow_apply,ite_eq_left he]
        exact congrArg z.1 (show elevate (active u) = u from he)
      rw [he']
      have hm : Measurable (fun x : Full d X => x u) :=
        measurable_iff_comap_le.mpr (le_localField (coordinate X)
          (show u ∈ E ∩ (evenPart A : Set (Node d)) from ⟨hu,mem_evenPart.mpr ⟨ha hu,he⟩⟩))
      exact hm.comp measurable_fst
    have he' : (fun z => redrawGrid K z u) = fun z : Source d X =>
        K.draw (support u) ((fun i => redrawGrid K z (child u i)),z.2 u) := by
      funext z
      unfold redrawGrid
      rw [grow_apply,ite_eq_right he]
    rw [he']
    exact (K.md _).comp ((Measurable.of_eval fun i => ih _ (child_lt u i)
      (hl (child_lt u i).le hu)).prodMk ((measurable_pi_apply _).comp measurable_snd))

def growing (K : Keys ρ) (s : I → Fin d → ℕ) (g : I → Cell (Face d) X → ℝ)
    (i : I) (z : Source d X) := g i (view (s i) (redrawGrid K z))

omit [Fintype I] in
theorem growing_local (K : Keys ρ) {s : I → Fin d → ℕ} {g : I → Cell (Face d) X → ℝ}
    (ha : ∀ i, inside (s i) ⊆ (A : Set (Node d)))
    (hm : ∀ i, Measurable (g i)) (hb : ∀ i x, ‖g i x‖ ≤ 1) :
    Local (keep (evenPart A) (fun i => inside (s i))) (growing K s g) := by
  refine ⟨fun i => ?_,fun i _ => hb i _⟩
  let _ : MeasurableSpace (Full d X) :=
    field X (inside (s i) ∩ (evenPart A : Set (Node d)))
  exact (hm i).comp (Measurable.of_eval fun j =>
    redrawGrid_node K (inside_lower _) (ha i) (mem_range_self j))

end Szemeredi.Moments.Grid
