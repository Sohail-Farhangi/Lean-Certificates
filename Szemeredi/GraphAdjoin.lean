module
public import Szemeredi.GraphRoot

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The induction data read on the old grid and one new physical variable -/

open MeasurableSpace Seeds
namespace Suffix
variable {k d a : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : ProbabilityMeasure (ShiftSpace k)}

abbrev topFace (d : ℕ) := opposite (0 : Fin (d+1))

theorem maximal_top (i : Face (d+1)) (h : topFace d ≤ i) : i = topFace d := by
  refine le_antisymm ?_ h
  intro r hr
  refine Finset.mem_erase.mpr ⟨fun e => ?_,Finset.mem_univ _⟩
  subst r
  exact i.property (Finset.eq_univ_of_forall fun t => by
    by_cases ht : t = 0
    · exact ht.symm ▸ hr
    · exact h (Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩))

theorem old_ne_top (r : Fin d) : opposite r.succ ≠ topFace d := by
  intro he
  have he' : (0 : Fin (d+1)) ∈ (opposite r.succ).val :=
    Finset.mem_erase.mpr ⟨Ne.symm (Fin.succ_ne_zero r),Finset.mem_univ _⟩
  rw [he] at he'
  exact Finset.notMem_erase _ _ he'

structure Adjoin (Ω : Type) [m : MeasurableSpace Ω] (μ : ProbabilityMeasure (ShiftSpace k))
    (d a : ℕ) where
  base : ProbabilityMeasure Ω
  M : Face (d+1) → MeasurableSpace Ω
  le : ∀ j, M j ≤ m
  cg : ∀ j, @CountablyGenerated Ω (M j)
  mono : Monotone M
  rel : ∀ j, RelativeTo (base : Measure Ω) (M j) (previous M j) (lower M j)
  ρ : ProbabilityMeasure (Ω × ShiftSpace k)
  ω : ProbabilityMeasure (Ω × ShiftSpace k)
  draw : Ω × unitInterval → ShiftSpace k
  local_draw : Measurable[(M (topFace d)).prod inferInstance] draw
  sampling : MeasurePreserving (fun z => (z.1,draw z)) ((base : Measure Ω).prod volume)
    (ρ : Measure (Ω × ShiftSpace k))
  labels : ∀ A, MeasurableSet[(lower M (topFace d)).prod inferInstance] A →
    (ρ : Measure (Ω × ShiftSpace k)) A = (ω : Measure (Ω × ShiftSpace k)) A
  old : ∀ i, i ≠ topFace d → ∀ A, MeasurableSet[M i] A →
    (base : Measure Ω) A = (ω : Measure (Ω × ShiftSpace k)) (Prod.fst ⁻¹' A)
  T : Axes k → Ω → Ω
  ht : ∀ z, T 1 z = z
  hm : ∀ g h z, T (g*h) z = T g (T h z)
  stable : ∀ g j, Measurable[M j,M j] (T g)
  ref : ∀ g, MeasurePreserving (Prod.map (T g) (outside k a g))
    (ρ : Measure (Ω × ShiftSpace k)) (ρ : Measure (Ω × ShiftSpace k))
  wit : ∀ g, MeasurePreserving (Prod.map (T g) (outside k a g))
    (ω : Measure (Ω × ShiftSpace k)) (ω : Measure (Ω × ShiftSpace k))
  row : Fin d → Ω → ShiftSpace k
  read : ∀ i, Measurable[M (opposite i.succ)] (row i)
  equiv : ∀ g i, ∀ᵐ z ∂(base : Measure Ω), row i (T g z) = outside k a g (row i z)
  diag : ∀ᵐ z ∂(ω : Measure (Ω × ShiftSpace k)), ∀ i, row i z.1 = z.2
  mp : MeasurePreserving Prod.snd (ω : Measure (Ω × ShiftSpace k)) (μ : Measure (ShiftSpace k))

namespace Adjoin
variable (P : Adjoin Ω μ d a)

theorem proj : MeasurePreserving Prod.fst (P.ρ : Measure (Ω × ShiftSpace k)) (P.base : Measure Ω) := by
  refine ⟨measurable_fst,?_⟩
  rw [← P.sampling.map_eq,Measure.map_map measurable_fst P.sampling.measurable]
  exact measurePreserving_fst.map_eq

theorem restrict_map (g : Axes k) (j : Face (d+1)) :
    Measurable[Root.attach P.M (topFace d) inferInstance j,Root.attach P.M (topFace d) inferInstance j]
      (Prod.map (P.T g) (outside k a g)) := by
  apply Measurable.of_comap_le
  by_cases h : j = topFace d
  · subst j
    rw [Root.at_root,MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,
      MeasurableSpace.comap_comp]
    apply sup_le_sup
    · change (lower P.M (topFace d)).comap (P.T g ∘ Prod.fst) ≤ _
      rw [← MeasurableSpace.comap_comp]
      apply MeasurableSpace.comap_mono
      rw [lower,local_comap]
      exact iSup_mono fun i => iSup_mono fun _ => (P.stable g i).comap_le
    · change (inferInstance : MeasurableSpace (ShiftSpace k)).comap (outside k a g ∘ Prod.snd) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (continuous_symShift _).measurable.comap_le
  · simp only [Root.attach,ite_eq_right h,MeasurableSpace.comap_comp]
    change (P.M j).comap (P.T g ∘ Prod.fst) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (P.stable g j).comap_le

theorem agreement (j : Face (d+1)) (A : Set (Ω × ShiftSpace k))
    (ha : MeasurableSet[Root.attach P.M (topFace d) inferInstance j] A) :
    (P.ρ : Measure _) A = (P.ω : Measure _) A := by
  by_cases h : j = topFace d
  · subst j
    rw [Root.at_root] at ha
    exact P.labels A ha
  · rw [show Root.attach P.M (topFace d) (inferInstance : MeasurableSpace (ShiftSpace k)) j =
        (P.M j).comap Prod.fst by simp [Root.attach,h]] at ha
    obtain ⟨B,hB,rfl⟩ := measurableSet_comap.mp ha
    rw [P.proj.measure_preimage (P.le _ _ hB).nullMeasurableSet]
    exact P.old _ h _ hB

end Adjoin
end Suffix
end Szemeredi.Graph
