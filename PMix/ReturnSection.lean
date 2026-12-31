module

public import PMix.ReturnBranches
public import PMix.TerminalFactor

/-! # The projective return section and the genuine-cut start

All structural assumptions of Section, including countability, coverage,
uniform distortion and a common contraction rate, are discharged here.
The dynamical predicate Section.good is a separate obligation.
-/
@[expose] public section
noncomputable section
open Matrix Set PMix.SectionMap PMix.Tree
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} [NeZero k] {r : Rows (Fin k)} {A B : List (Arrow (Fin k))}

theorem return_constants (hA : Walk r A r) (hB : Walk r B r)
    (ha : ∀ i j, 0 < product ℝ A i j) (hb : ∀ i j, 0 < product ℝ B i j) :
    let S := returnBranches hA hB ha
    ∃ δ c : ℝ, S.LinearBranches returnMatrix δ ∧ S.UniformRows returnMatrix c δ := by
  dsimp only
  obtain ⟨δ,hδ,hf⟩ := hB.slice_floor hb
  have hc := fun i : Gaps r A B ↦ (segment_walk hA hB i.property.1).positiveColumns
  have hl : (returnBranches hA hB ha).LinearBranches returnMatrix δ :=
    ⟨hδ,hB.slice_sigma,inter_subset_right,hf,fun _ _ _ ↦ rfl,hc⟩
  obtain ⟨c,hu⟩ := Branches.rows_of_right_factor (A := returnMatrix)
    (S := returnBranches hA hB ha) (product ℝ A) ha
    (fun i ↦ product ℝ (B ++ i.val))
    (fun i ↦ (hB.append i.property.1).positiveColumns.nonneg)
    (fun i ↦ product_append _ _ _) (fun i ↦ (hc i).col)
    hδ hl.simple hf (fun _ ↦ rfl)
  exact ⟨δ,c,hl,hu⟩

end PMix.Rauzy

namespace PMix.Reversal
open PMix.Rauzy

variable {n : ℕ} {A B : List (Arrow (Fin (n+2)))}

def markedSection (hA : Walk (reversal (n+1)) A (reversal (n+1)))
    (hB : Walk (reversal (n+1)) B (reversal (n+1)))
    (ha : ∀ i j, 0 < product ℝ A i j) (hb : ∀ i j, 0 < product ℝ B i j) :
    Section n :=
  let h := return_constants hA hB ha hb
  let H := (reversal_arena (Nat.succ_pos n)).choose_spec
  let hinit := initial_data (even_to_reversal n)
  { I := Gaps (reversal (n+1)) A B
    count := inferInstance
    S := returnBranches hA hB ha
    A := returnMatrix
    δ := h.choose
    c := h.choose_spec.choose
    H := h.choose_spec.choose_spec.1
    G := h.choose_spec.choose_spec.2
    hu := hB.slice_volume
    cover := H.return_cover hA hB ha
    initial := product ℝ (start n)
    inv := hinit.1
    col := hinit.2.1
    norm := fun x hx ↦ hinit.2.2 x (hB.slice_normal hx) }

theorem positiveWord_pos (d : ℕ) (i j : Fin (d+1)) :
    0 < product ℝ (positiveWord d) i j := by
  rw [product_positiveWord]
  exact positiveLoop_pos _ _ _ _

def explicitSection (n : ℕ) : Section n :=
  markedSection (walk_positiveLoop (n+1)) (walk_positiveLoop (n+1))
    (positiveWord_pos _) (positiveWord_pos _)

end PMix.Reversal
