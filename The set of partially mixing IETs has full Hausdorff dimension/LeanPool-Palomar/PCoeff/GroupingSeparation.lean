module

public import PCoeff.GroupingMinors

/-! # Separation survives grouping over a finite alphabet -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Grouping
open PMix.Wedge Matrix
open scoped Matrix
variable {k d : ℕ} {ι η : Type} {A : ι → Square k} {D : η → Square k} {δ : ℝ} {M N : Square k}


theorem words_finite [Finite ι] (d : ℕ) : {w : List ι | w.length < d}.Finite := by
  apply (Set.finite_range (fun v : Σ i : Fin d, Fin i.val → ι ↦ List.ofFn v.2)).subset
  intro w hw
  exact ⟨⟨⟨w.length,hw⟩,w.get⟩,List.ofFn_get w⟩

theorem carry_sep [Finite ι] (h : Separating A) (hd : 0 < d)
    (hc : ∀ w : Chunk ι d, ∃ j, D j = chunk A d w) : Separating D := by
  intro s hs ht V hv hthin x y hz
  let T := {w : List ι | w.length < d}
  let S := ⋃ w ∈ T, pull (multiply A w) '' s
  have hf : S.Finite := (words_finite d).biUnion fun _ _ ↦ hs.image _
  have he : s ⊆ S := by
    intro U hu
    exact Set.mem_iUnion₂.mpr ⟨[],hd,U,hu,pull_one U⟩
  refine h S hf ?_ V (he hv) hthin x y hz
  intro i U hu
  obtain ⟨l,hl,W,hw,rfl⟩ := Set.mem_iUnion₂.mp hu
  change l.length < d at hl
  rw [← pull_mul]
  by_cases heq : (i::l).length = d
  · obtain ⟨j,hj⟩ := hc ⟨i::l,heq⟩
    change D j = A i * multiply A l at hj
    rw [← hj]
    exact he (ht j hw)
  exact Set.mem_iUnion₂.mpr ⟨i::l,show (i::l).length < d from by simp only [List.length_cons] at *; omega,W,hw,rfl⟩

end Grouping

end PMix.Fixed
