module
public import Szemeredi.GraphSegment

/-! # Plain faces only depend on punctured labels and the new physical value -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace MeasurableSpace
namespace Szemeredi.Graph
open Backward
namespace Suffix.Entry
open Replicas Parts

variable {d : ℕ} {Y Z X : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [mx : MeasurableSpace X] [CountablyGenerated Z] [CountablyGenerated (Cell (Face d) Y)]

theorem plain_mem {U : Cell (Face d) Y → Z} {j : Face (d+1)} (hj : ¬ star j)
    {z w : space d Y × X}
    (h : ∀ s : Fin d → ℕ, s ≠ 0 → U (view s z.1) = U (view s w.1)) (hx : z.2 = w.2)
    {A : Set (space d Y × X)}
    (ha : MeasurableSet[Root.attach (layers U allPos) (topFace d) mx j] A) :
    z ∈ A ↔ w ∈ A := by
  by_cases he : j = topFace d
  · subst j
    rw [Root.at_root] at ha
    have hd : (Seeds.observed (labels U)).prod mx =
        (inferInstance : MeasurableSpace ((Moments.Grid.Off d → Z) × X)).comap
          (Prod.map (labels U) id) := by
      change _ = ((inferInstance : MeasurableSpace (Moments.Grid.Off d → Z)).prod mx).comap _
      simp only [Seeds.observed,MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp]
      rfl
    have hle := paired_mono mx (puncture (L := U) (B := allPos) (fun h => h rfl))
    rw [hd] at hle
    obtain ⟨C,_,rfl⟩ := measurableSet_comap.mp (hle _ ha)
    have hl : labels U z.1 = labels U w.1 := funext fun s => h _ s.prop
    change (labels U z.1,z.2) ∈ C ↔ (labels U w.1,w.2) ∈ C
    rw [hl,hx]
  · have heq : Root.attach (layers U allPos) (topFace d) mx j =
        (scope U allPos (tail j)).comap Prod.fst := by
      simp [Root.attach,he,layers,Split.combined,hj]
    rw [heq] at ha
    obtain ⟨C,hC,rfl⟩ := measurableSet_comap.mp ha
    exact scope_agree ⟨tail j,missing he⟩ h hC

section
variable {k a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {α β : ProbabilityMeasure (space d Y)}
    {L : Level D μ a} {S : Selected D a p}

set_option maxHeartbeats 1200000 in
theorem plain_equal (R : Entry L S α β) (i₀ : Fin d)
    (H : Split (α : Measure _) (scope id allPos) (scope (S.label L) allPos))
    (j : Face (d+1)) (hj : ¬ Parts.star j) (z w : film d k Y)
    (h : ∀ s : Fin d → ℕ, s ≠ 0 → S.label L (view s z.1) = S.label L (view s w.1))
    (hx : z.2 = w.2) :
    (R.adjoin i₀ allPos_inf (fun he => he rfl) H).fields.name z j =
      (R.adjoin i₀ allPos_inf (fun he => he rfl) H).fields.name w j := by
  let P := (R.adjoin i₀ allPos_inf (fun he => he rfl) H).fields
  have ht := (P.name_local j) (measurableSet_singleton (P.name w j))
  exact (plain_mem hj h hx ht).mpr rfl

end
end Suffix.Entry
end Szemeredi.Graph
