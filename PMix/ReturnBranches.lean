module

public import PMix.SliceBounds
public import PMix.Sections

/-! # The countable projective branch system of a marked cut -/
@[expose] public section
noncomputable section
open Matrix Set PMix.SectionMap PMix.Tree
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {N : ℕ} {r : Rows (Fin k)} {x : Fin k → ℝ}
  {A B v : List (Arrow (Fin k))}

theorem segment_into (hA : Walk r A r) (hB : Walk r B r) (hv : Walk r v r)
    (hp : ∀ i j, 0 < product ℝ A i j) :
    MapsTo (project (product ℝ (segment A B v))) (simplex k) (slice B) := by
  intro x hx
  have hc := (segment_walk hA hB hv).positiveColumns
  refine ⟨?_,mapsTo_project hc.nonneg hc.col hx⟩
  unfold project
  apply raw_smul _ (inv_pos.mpr (SectionMap.mass_pos hc.col hx))
  rw [segment,product_append,product_append,← mulVec_mulVec,← mulVec_mulVec]
  exact ⟨_,hv.product_pos (pos_mul_simplex hp hx),rfl⟩

def returnMatrix (i : Gaps r A B) := product ℝ (segment A B i.val)

variable [NeZero k]

theorem branch_image (hA : Walk r A r) (hB : Walk r B r) (i : Gaps r A B) :
    project (returnMatrix i) '' slice B = slice (marked A B i.val) :=
  (segment_walk hA hB i.property.1).slice_project hB

def returnBranches (hA : Walk r A r) (hB : Walk r B r)
    (hp : ∀ i j, 0 < product ℝ A i j) : Branches (Gaps r A B) (Fin k → ℝ) where
  base := slice B
  branch i := project (returnMatrix i)
  nonempty := hB.slice_nonempty
  compact := slice_compact _
  cont i := (segment_walk hA hB i.property.1).project_cont.mono (slice_closure _)
  into i := (segment_into hA hB i.property.1 hp).mono_left (slice_closure _)
  inj i := (segment_walk hA hB i.property.1).project_inj.mono inter_subset_right
  sep i j hne := by
    rw [branch_image hA hB,branch_image hA hB]
    exact (FirstGap.disjoint hA hB hne).mono inter_subset_left inter_subset_left

theorem return_one (hA : Walk r A r) (hB : Walk r B r)
    (hp : ∀ i j, 0 < product ℝ A i j) (i : Gaps r A B) :
    (returnBranches hA hB hp).U [i] = slice (marked A B i.val) := by
  rw [Branches.U_cons,Branches.U_nil]
  exact branch_image hA hB i

theorem Arena.return_cover (H : Arena r N) (hA : Walk r A r) (hB : Walk r B r)
    (hp : ∀ i j, 0 < product ℝ A i j) :
    let S := returnBranches hA hB hp
    S.base ≤ᵐ[coneNormal S.base] ⋃ i, S.U [i] := by
  dsimp only
  simp only [return_one]
  exact H.slice_cover hA hB

end PMix.Rauzy
