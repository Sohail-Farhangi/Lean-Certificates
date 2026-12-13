module
public import Szemeredi.GraphNoise

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # A random extension at a maximal node or at the common root -/

open Seeds MeasurableSpace

variable {Ω U Z J : Type} [PartialOrder J] [m : MeasurableSpace Ω]
  [n : MeasurableSpace U] [m' : MeasurableSpace Z]
  {μ : Measure Ω} {ν : Measure U} {π : Measure Z}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

omit m m' [PartialOrder J] in
theorem local_comap (M : J → MeasurableSpace Z) (f : Ω → Z) (S : Set J) :
    (localField M S).comap f = localField (fun j => (M j).comap f) S := by
  simp only [localField,MeasurableSpace.comap_iSup]

omit m n [PartialOrder J] in
theorem local_left (M : J → MeasurableSpace Ω) (N : J → MeasurableSpace (Ω × U))
    (S : Set J) (h : ∀ i ∈ S, N i ≤ (M i).comap Prod.fst) :
    localField N S ≤ (localField M S).comap Prod.fst :=
  iSup_le fun i => iSup_le fun hi => (h i hi).trans (comap_mono (le_localField M hi))

omit m [PartialOrder J] in
theorem local_both (M : J → MeasurableSpace Ω) (N : J → MeasurableSpace (Ω × U))
    (S : Set J) (h : ∀ i, N i ≤ (M i).prod n) :
    localField N S ≤ (localField M S).prod n :=
  iSup_le fun i => iSup_le fun hi => (h i).trans (paired_mono n (le_localField M hi))

omit m n [PartialOrder J] in
theorem local_keep (M : J → MeasurableSpace Ω) (N : J → MeasurableSpace (Ω × U))
    (S : Set J) (h : ∀ i ∈ S, (M i).comap Prod.fst ≤ N i) :
    (localField M S).comap Prod.fst ≤ localField N S := by
  rw [local_comap]
  exact iSup_le fun i => iSup_le fun hi => (h i hi).trans (le_localField N hi)

theorem noise_hierarchy {M : J → MeasurableSpace Ω} {N : J → MeasurableSpace (Ω × U)}
    (hm : ∀ i, M i ≤ m) (ho : Monotone M)
    (h : ∀ i, RelativeTo μ (M i) (previous M i) (lower M i))
    (hn : ∀ i, N i ≤ (M i).prod n)
    (hl : ∀ i, (lower M i).comap Prod.fst ≤ lower N i)
    (i : J) (hc : N i ≤ (M i).comap Prod.fst ∨
      previous N i ≤ (previous M i).comap Prod.fst ∨ n.comap Prod.snd ≤ lower N i) :
    RelativeTo (μ.prod ν) (N i) (previous N i) (lower N i) := by
  have hr : previous M i ≤ m := localField_le M hm _
  have hp := Split.below_self M ho i
  have hp' := Split.past M i
  have ht := Split.past N i
  have hr' := local_both M N (away i) hn
  rcases hc with hc|hc|hc
  · have hs := add_noise (ν := ν) ((h i).symm (hm i) hr hp) hr (hm i) hp' hp
    have hu := hs.symm (paired_mono _ hr) ((comap_mono (hm i)).trans le_sup_left)
      ((comap_mono hp').trans le_sup_left)
    exact fun A hA => RelativeTo.narrow hu ((comap_mono (hm i)).trans le_sup_left)
      (paired_mono _ hr) hr' ht (hl i) _ (hc A hA)
  · exact fun A hA => RelativeTo.narrow (add_noise (ν := ν) (h i) (hm i) hr hp hp')
      (paired_mono _ (hm i)) ((comap_mono hr).trans le_sup_left) hc ht (hl i) _ (hn i A hA)
  · exact fun A hA => RelativeTo.narrow (shared_noise (ν := ν) (h i) (hm i) hr hp hp')
      (paired_mono _ (hm i)) (paired_mono _ hr) hr' ht (sup_le (hl i) hc) _ (hn i A hA)

theorem transport_hierarchy {f : Ω → Z} (hf : MeasurePreserving f μ π)
    {N : J → MeasurableSpace Z} (hn : ∀ i, N i ≤ m')
    (h : ∀ i, RelativeTo μ ((N i).comap f) (previous (fun j => (N j).comap f) i)
      (lower (fun j => (N j).comap f) i)) (i : J) :
    RelativeTo π (N i) (previous N i) (lower N i) := by
  apply relative_map hf (hn i) (localField_le N hn _) (localField_le N hn _)
  rw [local_comap,local_comap]
  exact h i

end Szemeredi.Graph
