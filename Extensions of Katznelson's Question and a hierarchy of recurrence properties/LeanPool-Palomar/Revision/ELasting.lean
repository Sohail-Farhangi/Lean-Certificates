module
public import Revision.EBad

/-! Passage of the bad-event estimate through both countable limits. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B : Set X} {δ : ℝ}

variable {F : ℕ → MeasurableSpace X} {D : ℕ → Set X}


def lasting (D : ℕ → Set X) := ⋂ i, rest D i

namespace Bad
variable (h : Bad μ A δ F D)
include h

omit [IsProbabilityMeasure μ] in
theorem rest_meas (i : ℕ) : MeasurableSet[F i] (rest D i) :=
  MeasurableSet.iUnion (h.run_meas i)

omit [IsProbabilityMeasure μ] in
theorem lasting_meas (i : ℕ) : MeasurableSet[F i] (lasting D) := by
  have hh : lasting D = ⋂ k, rest D (i+k) := by
    ext x
    simp only [lasting,Set.mem_iInter]
    exact ⟨fun f k => f (i+k),fun f k => decreasing (Nat.le_add_left k i) (f k)⟩
  rw [hh]
  exact MeasurableSet.iInter fun k =>
    h.anti (Nat.le_add_right i k) _ (h.rest_meas _)

theorem rest_low (ha : MeasurableSet A) (i : ℕ) :
    μ.real (rest D i ∩ A) ≤ δ * μ.real (rest D i) := by
  have hh : Monotone (fun k => run D i k ∩ A) :=
    fun _ _ h => Set.inter_subset_inter (windows i h) Set.Subset.rfl
  unfold rest
  rw [Set.iUnion_inter]
  exact le_of_tendsto_of_tendsto (limit_union hh)
    (tendsto_const_nhds.mul (limit_union (windows i))) (Eventually.of_forall (h.run_low ha i))

theorem lasting_low (ha : MeasurableSet A) :
    μ.real (lasting D ∩ A) ≤ δ * μ.real (lasting D) := by
  have hh : Antitone (fun i => rest D i ∩ A) :=
    fun _ _ h => Set.inter_subset_inter (decreasing h) Set.Subset.rfl
  have hm (i) := h.below i _ (h.rest_meas i)
  have ht : lasting D ∩ A = ⋂ i, rest D i ∩ A := by
    ext x
    simp only [lasting,Set.mem_iInter,Set.mem_inter_iff]
    exact ⟨fun h i => ⟨h.1 i,h.2⟩,fun h => ⟨fun i => (h i).1,(h 0).2⟩⟩
  rw [ht]
  exact le_of_tendsto_of_tendsto (limit_inter hh (fun i => (hm i).inter ha))
    (tendsto_const_nhds.mul (limit_inter decreasing hm)) (Eventually.of_forall (h.rest_low ha))

end Bad

end Katznelson.TailBound
end
