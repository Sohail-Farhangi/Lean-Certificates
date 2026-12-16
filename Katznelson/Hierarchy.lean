module
public import Katznelson.TestLevels
public import Katznelson.RotationTest

/-! The full chain in the introduction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- All proper inclusions and the intersection in (1.1).
Here each class is a subset of the power set of the natural numbers. -/
theorem hierarchy :
    {R | TRn 1 R} ⊂ {R | Bohr R} ∧
    (∀ n : ℕ, 1 ≤ n → {R | TRn (n+1) R} ⊂ {R | TRn n R}) ∧
    (⋂ n : ℕ, ⋂ _ : 1 ≤ n, {R | TRn n R}) = {R | TRfin R} ∧
    {R | TRcount R} ⊂ {R | TRfin R} ∧
    {R | TopRec R} ⊂ {R | TRcount R} := by
  refine ⟨⟨fun _ h => Rotations.from_test (Rotations.tr_one h),?_⟩,
    fun n _ => ⟨fun _ h => weaker_level h (Nat.le_succ _),?_⟩,?_,
    ⟨fun _ h => count_then_fin h,?_⟩,⟨fun _ h => top_then_count h,?_⟩⟩
  · intro hs
    obtain ⟨R,Y,_,_,hb,hu,_,ha⟩ := bohr_corollary
    exact strict_test_failure hu ha (hs hb)
  · intro hs
    obtain ⟨R,_,hm,hn,_⟩ := finite_step n
    exact hn (hs hm)
  · ext R
    simp only [mem_iInter,mem_ofPred_eq]
    exact finite_intersection.symm
  · intro hs
    obtain ⟨R,_,hm,hn,_⟩ := countable_step
    exact hn (hs hm)
  · intro hs
    obtain ⟨R,_,hm,hn,_⟩ := cantor_step
    exact hn (hs hm)

end Katznelson.Paper
end
