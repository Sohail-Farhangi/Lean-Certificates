module
public import Szemeredi.GraphAppend
public import Szemeredi.ArrayGrowLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Passing from a co-infinite reservoir to every positive index -/
open Seeds.Grid MeasurableSpace
namespace Replicas
variable {d : ℕ} {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [CountablyGenerated Z]

def allPos := {n : ℕ | n ≠ 0}
def sparse := {n : ℕ | ∃ i, n = 2 * (i+1)}

theorem allPos_inf : allPos.Infinite :=
  Set.infinite_range_of_injective Nat.succ_injective |>.mono (by rintro _ ⟨n,rfl⟩; exact Nat.succ_ne_zero _)

theorem sparse_inf : sparse.Infinite := by
  have h : Function.Injective fun n : ℕ => 2 * (n+1) := by intro i j hij; dsimp at hij; omega
  exact (Set.infinite_range_of_injective h).mono (by rintro _ ⟨n,rfl⟩; exact ⟨n,rfl⟩)

theorem spare_inf : sparseᶜ.Infinite := by
  have h : Function.Injective fun n : ℕ => 2 * n + 1 := by intro i j hij; dsimp at hij; omega
  apply (Set.infinite_range_of_injective h).mono
  rintro _ ⟨n,rfl⟩ ⟨i,hi⟩
  change 2*n + 1 = 2*(i+1) at hi
  omega

def twice (z : space d Y) := z ∘ reindex (fun _ n => 2 * n)

theorem twice_mp {ρ : ProbabilityMeasure (Cell (Face d) Y)} (K : Hierarchy.Keys ρ) :
    MeasurePreserving twice (gridRef K : Measure (space d Y)) (gridRef K : Measure _) := by
  apply push_mp (g := twice) (gridRef_mp K) (Measurable.of_eval fun _ => measurable_pi_apply _)
  let f : Fin d → ℕ → ℕ := fun _ n => 2 * n
  have h : ∀ i, Function.Injective (f i) := by intro i r s hrs; unfold f at hrs; omega
  rw [show twice ∘ roll K = roll K ∘ (fun u => u ∘ reindex f) from
    funext fun u => (roll_reindex K u).symm]
  exact (gridRef_mp K).comp (noise_on (reindex_injective h))

omit [MeasurableSpace Y] in
theorem double_code (L : Cell (Face d) Y → Z) (s : Fin d → ℕ) (n : ℕ) :
    twice ⁻¹' codes L (s,n) = codes L (fun i => 2 * s i,n) := by
  have he : view s ∘ twice = view (X := Y) (fun i => 2 * s i) :=
    funext fun z => funext fun i => congrArg z (reindex_cell (fun _ n => 2*n) s i)
  unfold codes
  exact congrArg (fun f => (L ∘ f) ⁻¹' natGeneratingSequence Z n) he

omit [MeasurableSpace Y] in
theorem double_scope (L : Cell (Face d) Y → Z) (I : Finset (Fin d)) :
    (scope L allPos I).comap twice = scope L sparse I := by
  unfold scope Seeds.Array.scope Seeds.Array.field
  rw [MeasurableSpace.comap_generateFrom]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨⟨s,n⟩,hs,rfl⟩,rfl⟩
    refine ⟨(fun i => 2*s i,n),?_,(double_code L s n).symm⟩
    intro i
    change 2 * s i ∈ sparse ∨ (i ∈ I ∧ 2 * s i = 0)
    rcases hs i with hi|⟨hi,he⟩
    · change s i ≠ 0 at hi
      exact Or.inl ⟨s i - 1,by omega⟩
    · exact Or.inr ⟨hi,by change s i = 0 at he; rw [he,mul_zero]⟩
  · rintro _ ⟨⟨s,n⟩,hs,rfl⟩
    let t := fun i => s i / 2
    have h (i) : (t i ∈ allPos ∨ i ∈ I ∧ t i = 0) ∧ 2*t i = s i := by
      unfold t
      rcases hs i with ⟨j,hj⟩|⟨hi,he⟩
      · change s i = 2*(j+1) at hj
        exact ⟨Or.inl (show s i / 2 ≠ 0 by omega),by omega⟩
      · change s i = 0 at he
        exact ⟨Or.inr ⟨hi,by omega⟩,by omega⟩
    refine ⟨_,⟨(t,n),fun i => (h i).1,rfl⟩,?_⟩
    rw [double_code,show (fun i => 2 * t i) = s from funext fun i => (h i).2]

end Replicas
end Szemeredi.Graph
