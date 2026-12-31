module

public import PMix.SeamStack

/-! # The two ways of cutting the combined side -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n]



namespace Board
variable (B : Board e n)


theorem split_inj (b : Bool) : Function.Injective (B.splitEdge b) := by
  have h (p : Strip B.extent) : B.mergeRaw b (B.splitEdge b p).val = p.val := by
    rcases p with ⟨⟨i,y⟩,_⟩
    by_cases hi : i = 0
    · subst i
      simp only [splitEdge,splitRaw,ite_true]
      split
      · simp [mergeRaw]
      simp [mergeRaw,(ends_ne b).symm]
    simp [splitEdge,splitRaw,hi,mergeRaw,middle hi b,middle hi (!b)]
  intro p q he
  exact Subtype.ext ((h p).symm.trans ((congrArg (fun r ↦ B.mergeRaw b r.val) he).trans (h q)))

theorem split_surj (b : Bool) : Function.Surjective (B.splitEdge b) := by
  rintro ⟨⟨i,y⟩,hy⟩
  change y ∈ Ico 0 (B.r i) at hy
  by_cases hi : i = endLabel n b
  · subst i
    have hm : y ∈ Ico 0 (B.extent 0) := by
      rw [B.extent_zero b]
      exact ⟨hy.1,by linarith [hy.2,B.large (endLabel n (!b)),B.band.pos]⟩
    refine ⟨⟨(0,y),hm⟩,Subtype.ext ?_⟩
    simp [splitEdge,splitRaw,hy.2]
  by_cases hj : i = endLabel n (!b)
  · subst i
    have hm : y + B.r (endLabel n b) ∈ Ico 0 (B.extent 0) := by
      rw [B.extent_zero b]
      exact ⟨by linarith [hy.1,B.large (endLabel n b),B.band.pos],by linarith [hy.2]⟩
    have he : ¬ y + B.r (endLabel n b) < B.r (endLabel n b) := by linarith [hy.1]
    refine ⟨⟨(0,_),hm⟩,Subtype.ext ?_⟩
    simp [splitEdge,splitRaw,he]
  have h : i ≠ 0 ∧ i ≠ Fin.last n := by
    cases b <;> simp [endLabel] at hi hj <;> exact ⟨by assumption,by assumption⟩
  cases i using Fin.lastCases with
  | last => exact (h.2 rfl).elim
  | cast j =>
    have hj : j ≠ 0 := fun he ↦ h.1 (by rw [he,Fin.castSucc_zero])
    have hm : y ∈ Ico 0 (B.extent j) := by simpa [extent,hj] using hy
    refine ⟨⟨(j,_),hm⟩,Subtype.ext ?_⟩
    simp [splitEdge,splitRaw,hj]

def stack (b : Bool) : Strip B.extent ≃ Strip B.r :=
  Equiv.ofBijective _ ⟨B.split_inj b,B.split_surj b⟩

end Board
end PMix.Sectors
