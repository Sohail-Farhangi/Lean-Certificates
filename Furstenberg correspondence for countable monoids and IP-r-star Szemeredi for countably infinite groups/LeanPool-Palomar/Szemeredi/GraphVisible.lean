module
public import Szemeredi.GraphScope
public import Szemeredi.GraphDiagonal
public import Szemeredi.GraphAdjoined

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The information available on old faces and their exterior action -/
open Seeds.Grid MeasurableSpace
namespace Replicas

variable {d : ℕ} {Y Z : Type} [my : MeasurableSpace Y] [mz : MeasurableSpace Z]
    [CountablyGenerated Z] {D : Cell (Face d) Y → Z} {B : Set ℕ} {I : Finset (Fin d)}

omit my in
theorem stable {T : space d Y → space d Y} {u : Z → Z} (hu : Measurable u)
    (h : ∀ s z, D (view s (T z)) = u (D (view s z))) :
    Measurable[scope D B I,scope D B I] T := by
  apply Measurable.of_comap_le
  rw [scope,Seeds.Array.scope,Seeds.Array.field,MeasurableSpace.comap_generateFrom]
  refine generateFrom_le ?_
  rintro _ ⟨_,⟨⟨s,n⟩,hs,rfl⟩,rfl⟩
  have hg : Measurable[scope D B I] (u ∘ D ∘ view s) := hu.comp (scope_read hs)
  have he : (D ∘ view s) ∘ T = u ∘ D ∘ view s := funext (h s)
  change MeasurableSet[scope D B I] (((D ∘ view s) ∘ T) ⁻¹' natGeneratingSequence Z n)
  rw [he]
  exact hg (measurableSet_natGeneratingSequence _)

variable [CountablyGenerated (Cell (Face d) Y)]

theorem allowed {r : Fin d} (hr : r ∉ I) (h0 : 0 ∉ B) :
    scope (id : Cell (Face d) Y → Cell (Face d) Y) B I ≤ field Y (avoiding r) := by
  apply scope_le
  intro s hs
  have hsr : s r ≠ 0 := fun e => (hs r).elim (fun h => h0 (e ▸ h)) (fun h => hr h.1)
  change Measurable[field Y (avoiding r)] (view s)
  let : MeasurableSpace (space d Y) := field Y (avoiding r)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_comap_le
  apply Seeds.le_localField (coordinate Y)
  change (cell s i).val r ≠ some 0
  by_cases h : r ∈ i.val <;> simp [h,hsr]

theorem read_old (r : Fin d) (hB : B.Nonempty) :
    Measurable[scope (id : Cell (Face d) Y → Cell (Face d) Y) B (opposite r).val]
      (fun z => view 0 z (opposite r)) := by
  obtain ⟨b,hb⟩ := hB
  let s : Fin d → ℕ := fun i => if i = r then b else 0
  have hs : zone B (opposite r).val s := by
    intro i
    by_cases hi : i = r
    · left
      simpa [s,hi] using hb
    · exact Or.inr ⟨Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,by simp [s,hi]⟩
  have he : cell s (opposite r) = cell 0 (opposite r) :=
    cell_eq _ _ _ (fun i hi => by simp [s,(Finset.mem_erase.mp hi).1])
  have h := scope_read (D := (id : Cell (Face d) Y → Cell (Face d) Y)) hs
  have ht := (measurable_pi_apply (opposite r)).comp h
  simpa only [view,Function.comp_def,id_eq,he] using ht

end Replicas
end Szemeredi.Graph
