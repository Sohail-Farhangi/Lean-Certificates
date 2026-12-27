module
public import Revision.WPeak

/-! Boundedness above of all forward sums is an invariant condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

def controlled : Set X := ⋃ k : ℕ, ⋂ n, {x | peak T f n x ≤ (k:ℝ)}

theorem iff_controlled (x : X) : x ∈ controlled T f ↔ ∃ M : ℝ, ∀ n, peak T f n x ≤ M := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
    exact ⟨k,fun n => Set.mem_iInter.mp hk n⟩
  · rintro ⟨M,hM⟩
    obtain ⟨k,hk⟩ := exists_nat_gt M
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iInter.mpr fun n => (hM n).trans hk.le⟩

theorem invariant : T 1 ⁻¹' controlled T f = controlled T f := by
  ext x
  rw [Set.mem_preimage,iff_controlled,iff_controlled]
  constructor
  · rintro ⟨M,hm⟩
    refine ⟨max 0 (f x + M),fun n => ?_⟩
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact max_le_max (le_refl 0) (add_le_add (le_refl (f x)) (hm n))
  · rintro ⟨M,hm⟩
    refine ⟨M - f x,fun n => ?_⟩
    exact le_sub_iff_add_le'.mpr ((le_max_right _ _).trans (hm (n+1)))

theorem sum_le (n : ℕ) (x : X) :
    ∑ i ∈ Finset.range n, f (T i x) ≤ peak T f n x := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,T.zero,Nat.cast_succ,T.add]
    rw [add_comm]
    exact (add_le_add (le_refl _) (ih (T 1 x))).trans (le_max_right _ _)

end Generic

end Katznelson.Lifting
end
