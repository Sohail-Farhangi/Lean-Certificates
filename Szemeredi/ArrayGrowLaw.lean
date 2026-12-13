module
public import Szemeredi.ArrayGrow

/-! # The law of the grid after adding fresh auxiliary nodes -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform)

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

theorem roll_reindex {f : Fin d → ℕ → ℕ} (u : Noise d) :
    roll K (u ∘ reindex f) = roll K u ∘ reindex f := by
  funext j
  obtain ⟨s,i,hj⟩ : ∃ s i, j = cell s i := ⟨_,_,(cell_address j).symm⟩
  rw [hj]
  let t := fun r => f r (s r)
  change (roll K (u ∘ reindex f) ∘ cell s) i = roll K u (reindex f (cell s i))
  rw [roll_cell,reindex_cell]
  have he : (u ∘ reindex f) ∘ cell s = u ∘ cell t := funext fun k =>
    congrArg u (reindex_cell f s k)
  rw [he,← roll_cell]
  rfl

theorem grow_cut (z : Noise d × Noise d) :
    grow K (roll K (z.1 ∘ elevate),z.2) =
      roll K (Independent.cut {j | onlyA j} z) := by
  let u := Independent.cut {j | onlyA j} z
  have he : u ∘ elevate = z.1 ∘ elevate := by
    funext j
    simp [u,Independent.cut]
  funext j
  induction j using (node_wf d).induction with
  | h j ih =>
    rw [grow_apply]
    by_cases h : onlyA j
    · rw [ite_eq_left h,← he]
      have hr : roll K (u ∘ elevate) = roll K u ∘ elevate := roll_reindex K u
      simp only [hr, Function.comp_apply,show elevate (active j) = j from h]
      rfl
    rw [ite_eq_right h,roll_draw K _ j]
    have hh : u j = z.2 j := by simp [u,Independent.cut,h]
    exact congrArg (K.draw (support j)) (Prod.ext
      (funext fun i => ih _ (child_lt j i)) hh.symm)

theorem grow_mp :
    MeasurePreserving (grow K) ((gridRef K : Measure (Full d X)).prod (noise (Node d)))
      (gridRef K : Measure (Full d X)) := by
  have ht := ((gridRef_mp K).comp (noise_on elevate_inj)).prod (MeasurePreserving.id (noise (Node d)))
  apply push_mp ht (grow_meas K)
  have he : grow K ∘ Prod.map (roll K ∘ fun u => u ∘ elevate) id =
      roll K ∘ Independent.cut {u | onlyA u} := funext (grow_cut K)
  rw [he]
  exact (gridRef_mp K).comp (Independent.cut_mp (independent_fields _) _)

theorem even_elevate (σ : Fin d → Equiv.Perm ℕ) (u : Node d) :
    rename (evenAt σ) (elevate u) = elevate (rename σ u) := by
  refine Subtype.ext (funext fun i => ?_)
  cases h : u.val i <;> simp [rename,evenAt,evenPerm,elevate,h]

theorem even_active (σ : Fin d → Equiv.Perm ℕ) (u : Node d) :
    active (rename (evenAt σ) u) = rename σ (active u) := by
  refine Subtype.ext (funext fun i => ?_)
  cases h : u.val i with
  | none => simp [active,rename,h]
  | some n =>
    by_cases he : n%2 = 0 <;> simp [active,rename,h,evenAt,evenPerm,he]

theorem onlyA_perm (σ : Fin d → Equiv.Perm ℕ) (u : Node d) :
    onlyA (rename (evenAt σ) u) ↔ onlyA u := by
  rw [onlyA,even_active,← even_elevate,(rename_inj _).eq_iff]
  rfl

theorem child_cell (s : Fin d → ℕ) (i j : Face d) (hi : i < j) :
    cell (address (cell s j)) i = cell s i := by
  have ht := cell_of_le (u := cell s i) (x := address (cell s j))
    (i := support (cell s j)) (by rw [cell_address]; exact (cell_lt hi).le)
  rwa [support_cell] at ht

theorem grow_cell (z : Source d X) (s : Fin d → ℕ) (j : Face d)
    (h : ¬ onlyA (cell s j)) :
    grow K z (cell s j) = K.draw j ((fun i => grow K z (cell s i.val)),z.2 (cell s j)) := by
  rw [grow_apply,ite_eq_right h]
  have aux (u : Node d) (h1 : support u = j) (h2 : ∀ i, i < j → cell (address u) i = cell s i) :
      K.draw (support u) ((fun i => grow K z (child u i)),z.2 u) =
        K.draw j ((fun i => grow K z (cell s i.val)),z.2 u) := by
    subst j
    exact congrArg _ (Prod.ext (funext fun i => congrArg (grow K z) (h2 _ i.prop)) rfl)
  exact aux _ (support_cell _ _) fun i hi => child_cell _ _ _ hi

end Szemeredi.Seeds.Grid
