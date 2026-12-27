module
public import Szemeredi.GraphPredict

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Bounds after correcting the finite predictions -/

theorem bound_off {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {A B E : Set Ω} (h : ∀ x, x ∉ E → (x ∈ A ↔ x ∈ B)) :
    dist (μ.real A) (μ.real B) ≤ μ.real E := by
  have h₁ : A ⊆ B ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inr he
    · exact Or.inl ((h x he).mp hx)
  have h₂ : B ⊆ A ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inr he
    · exact Or.inl ((h x he).mpr hx)
  have hl := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
  have hr := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

namespace Diagram.Recording
variable {X Y R J G : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Semigroup G] [Fintype J] {D : Diagram J Y R X}
    {F : Finset (RowIndex R X)} {K : Finset (LawIndex J Y)}
    {B : Type} [MeasurableSpace B] (C : Recording D F K B) (V : Motions G R X)

def miss (t : J → Y → B) (a : D.Maps) (j : J) : Set Y :=
  {y | t j y ≠ C.code j (a j y)}

omit [Fintype J] in
theorem physical_bound (t : J → Y → B) (a : D.Maps) (g : G) (r : F) :
    (D.present V).cost r.val.1 r.val.2.val (g,a) ≤ C.error V g t r +
      (D.marg (D.face r.val.1) : Measure Y).real (C.miss t a (D.face r.val.1)) := by
  have hi : (D.present V).bad r.val.1 r.val.2.val (g,a) ⊆
      C.wrong V g t r ∪ C.miss t a (D.face r.val.1) := by
    intro y hy
    by_cases hm : y ∈ C.miss t a (D.face r.val.1)
    · exact Or.inr hm
    left
    have h := not_not.mp hm
    change ¬ (t (D.face r.val.1) y ∈ C.observe r ↔ _)
    rw [h]
    have he := Set.ext_iff.mp (C.recorded r) (a (D.face r.val.1) y)
    simp only [mem_preimage,condition] at he
    rw [he]
    exact hy
  exact (measureReal_mono hi).trans (measureReal_union_le _ _)

theorem law_bound [MeasurableEq B] {t : J → Y → B} (ht : ∀ j, Measurable (t j))
    (a : D.Maps) (g : G) (k : K) :
    dist (((D.present V).law k.val.1 : Measure (Cell J Y)).real
      ((D.present V).maps.motion.act (g,a) ⁻¹' k.val.2.val)) (C.testProb t k) ≤
      ∑ j, (D.marg j : Measure Y).real (C.miss t a j) := by
  have he : (D.present V).law k.val.1 = D.input k.val.1 := by cases k.val.1 <;> rfl
  rw [he]
  let E := ⋃ j, (fun z : Cell J Y => z j) ⁻¹' C.miss t a j
  refine (bound_off _ (E := E) ?_).trans ?_
  · intro z hz
    have hr : collect t z = collect C.code (D.applyMaps a z) := by
      funext j
      exact not_not.mp fun h => hz (mem_iUnion.mpr ⟨j,h⟩)
    change D.applyMaps a z ∈ k.val.2.val ↔ collect t z ∈ C.decode k
    rw [hr]
    exact (Set.ext_iff.mp (C.decoded k) _).symm
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    have hm : MeasurableSet (C.miss t a j) :=
      (measurableSet_eq_fun (ht j) ((C.meas j).comp (a j).mp.measurable)).compl
    exact ((D.input_mp k.val.1 j).measureReal_preimage hm.nullMeasurableSet).le

end Diagram.Recording
end Szemeredi.Graph
