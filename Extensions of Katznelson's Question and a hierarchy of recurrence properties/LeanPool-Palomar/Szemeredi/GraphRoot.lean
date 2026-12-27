module
public import Szemeredi.GraphFortify

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Adding a physical value on just one maximal face -/

open MeasurableSpace Seeds

namespace Root

variable {J Ω X U : Type} [PartialOrder J] [m : MeasurableSpace Ω]
    [x : MeasurableSpace X] [n : MeasurableSpace U] {M : J → MeasurableSpace Ω}
    {j : J} {μ : Measure Ω} {ν : Measure U} {η : Measure (Ω × X)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

open scoped Classical
abbrev attach (M : J → MeasurableSpace Ω) (j : J) (x : MeasurableSpace X) (i : J) :=
  if i = j then (lower M j).prod x else (M i).comap (Prod.fst : Ω × X → Ω)

omit m in
theorem same (hj : ∀ t, j ≤ t → t = j) {i r : J} (hir : i < r) :
    attach M j x i = (M i).comap Prod.fst := by
  have hi : i ≠ j := fun e => hir.ne (e.trans (hj r (e ▸ hir.le)).symm)
  simp [attach,hi]

omit m in
theorem at_root : attach M j x j = (lower M j).prod x := by simp [attach]

omit m in
theorem mono (hj : ∀ t, j ≤ t → t = j) (h : Monotone M) : Monotone (attach M j x) := by
  intro i r hir
  rcases hir.eq_or_lt with rfl|hi
  · exact le_rfl
  rw [same hj hi]
  by_cases hr : r = j
  · subst r
    rw [at_root]
    exact (comap_mono (le_localField M (show i ∈ Iio j from hi))).trans le_sup_left
  · simp only [attach,ite_eq_right hr]
    exact comap_mono (h hir)

theorem attach_le (h : ∀ i, M i ≤ m) (i : J) :
    attach M j x i ≤ (inferInstance : MeasurableSpace (Ω × X)) := by
  by_cases hi : i = j
  · subst i
    rw [at_root]
    exact paired_mono _ (localField_le M h _)
  · simp only [attach,ite_eq_right hi]
    exact (comap_mono (h i)).trans le_sup_left

omit m in
theorem cg_sup {ι : Sort*} [Countable ι] (A : ι → MeasurableSpace Ω)
    (h : ∀ i, @CountablyGenerated Ω (A i)) : @CountablyGenerated Ω (⨆ i, A i) := by
  choose b hb he using fun i => (h i).isCountablyGenerated
  exact @CountablyGenerated.mk _ (⨆ i, A i) ⟨⋃ i, b i,countable_iUnion hb,by simp only [he,iSup_generateFrom]⟩

omit m in
theorem attach_cg [Countable J] [CountablyGenerated X]
    (h : ∀ i, @CountablyGenerated Ω (M i)) (i : J) :
    @CountablyGenerated (Ω × X) (attach M j x i) := by
  by_cases hi : i = j
  · subst i
    rw [at_root]
    apply Suffix.Fields.cg_prod _ inferInstance
    exact cg_sup _ fun t => cg_sup _ fun _ => h t
  · rw [show attach M j x i = (M i).comap Prod.fst by simp [attach,hi]]
    exact @CountablyGenerated.comap _ _ (M i) (h i) Prod.fst


theorem attach_relative (hj : ∀ t, j ≤ t → t = j)
    (hm : ∀ i, M i ≤ m) (ho : Monotone M)
    (h : ∀ i, RelativeTo μ (M i) (previous M i) (lower M i))
    {g : Ω × U → X} (hg : Measurable[(M j).prod n] g)
    (hf : MeasurePreserving (fun z => (z.1,g z)) (μ.prod ν) η) (i : J) :
    RelativeTo η (attach M j x i) (previous (attach M j x) i) (lower (attach M j x) i) := by
  refine transport_hierarchy hf (attach_le hm) ?_ i
  let f : Ω × U → Ω × X := fun z => (z.1,g z)
  let N := fun r => (attach M j x r).comap f
  have he {r} (hr : r ≠ j) : N r = (M r).comap Prod.fst := by
    simp only [N,attach,ite_eq_right hr,MeasurableSpace.comap_comp]
    rfl
  have hn (r) : N r ≤ (M r).prod n := by
    by_cases hr : r = j
    · subst r
      unfold N
      rw [at_root,MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,
        MeasurableSpace.comap_comp]
      exact sup_le ((comap_mono (Split.below_self _ ho j)).trans le_sup_left) hg.comap_le
    · rw [he hr]
      exact le_sup_left
  intro t
  refine noise_hierarchy hm ho h hn ?_ t ?_
  · intro r
    apply local_keep
    intro l hl
    have hlr : l < r := hl
    exact (he (fun e => hlr.ne (e.trans (hj r (e ▸ hlr.le)).symm))).ge
  · by_cases ht : t = j
    · subst t
      exact Or.inr (Or.inl (local_left _ _ _ fun r hr =>
        (he (fun e => hr (ge_of_eq e))).le))
    · exact Or.inl (he ht).le

end Root
end Szemeredi.Graph
