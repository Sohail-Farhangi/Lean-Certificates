module
public import Szemeredi.ArrayGrowFresh
public import Szemeredi.ArrayExposure

/-! # Compatibility of fresh-node draws with permutations and restrictions -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform)

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

theorem grow_permute (σ : Fin d → Equiv.Perm ℕ) (z : Source d X) :
    grow K (permute σ z) = grow K z ∘ rename (evenAt σ) := by
  funext u
  obtain ⟨s,j,rfl⟩ : ∃ s j, u = cell s j := ⟨_,_,(cell_address u).symm⟩
  induction j using (Graph.Hierarchy.wfOrder (Face d)).induction with
  | h j ih =>
    simp only [Function.comp_apply] at ih ⊢
    by_cases h : onlyA (cell s j)
    · rw [grow_apply,ite_eq_left h,grow_apply,ite_eq_left ((onlyA_perm _ _).mpr h),even_active]
      rfl
    have hh := mt (onlyA_perm σ _).mp h
    rw [rename_cell] at hh ⊢
    rw [grow_cell _ _ _ _ h,grow_cell _ _ _ _ hh]
    simp only [rename_cell] at ih
    exact congrArg (K.draw j) (Prod.ext (funext fun i => ih _ i.prop)
      (congrArg z.2 (rename_cell _ _ _)))

theorem branch_origin (s : Fin d → ℕ) (u : Node d) :
    onlyA (branch s u) ↔ origin u := by
  rw [onlyA_iff]
  constructor
  · intro h i n hn
    have he := h i (shell (s i) n) (by simp [branch,hn])
    unfold shell at he
    split at he <;> omega
  intro h i n hn
  cases hu : u.val i with
  | none => simp [branch,hu] at hn
  | some a =>
    have ha := h i a hu
    simp [branch,hu,ha,shell] at hn
    omega

def refresh (z : Pack d X) : Full d X :=
  (node_wf d).fix (C := fun _ => X) fun u f =>
    if origin u then z.1 (zeroSupport u) else
      K.draw (support u) ((fun i => f (child u i) (child_lt u i)),z.2 u)

theorem refresh_apply (z : Pack d X) (u : Node d) :
    refresh K z u = if origin u then z.1 (zeroSupport u) else
      K.draw (support u) ((fun i => refresh K z (child u i)),z.2 u) := by
  unfold refresh
  rw [WellFounded.fix_eq]

theorem refresh_cell (z : Pack d X) (s : Fin d → ℕ) (j : Face d)
    (h : ¬ origin (cell s j)) :
    refresh K z (cell s j) = K.draw j ((fun i => refresh K z (cell s i.val)),z.2 (cell s j)) := by
  rw [refresh_apply,ite_eq_right h]
  have aux (u : Node d) (h1 : support u = j) (h2 : ∀ i, i < j → cell (address u) i = cell s i) :
      K.draw (support u) ((fun i => refresh K z (child u i)),z.2 u) =
        K.draw j ((fun i => refresh K z (cell s i.val)),z.2 u) := by
    subst j
    exact congrArg _ (Prod.ext (funext fun i => congrArg (refresh K z) (h2 _ i.prop)) rfl)
  exact aux _ (support_cell _ _) fun i hi => child_cell _ _ _ hi

theorem grow_branch (s : Fin d → ℕ) (z : Source d X) :
    grow K z ∘ branch s = refresh K (z.1 ∘ cell s,z.2 ∘ branch s) := by
  funext u
  obtain ⟨t,j,rfl⟩ : ∃ t j, u = cell t j := ⟨_,_,(cell_address u).symm⟩
  induction j using (Graph.Hierarchy.wfOrder (Face d)).induction with
  | h j ih =>
    simp only [Function.comp_apply] at ih ⊢
    by_cases h : origin (cell t j)
    · rw [grow_apply,ite_eq_left ((branch_origin _ _).mpr h),active_branch,refresh_apply,ite_eq_left h]
      rfl
    have hh := mt (branch_origin s _).mp h
    simp only [branch,reindex_cell] at hh ih ⊢
    rw [grow_cell _ _ _ _ hh,refresh_cell _ _ _ _ h]
    exact congrArg (K.draw j) (Prod.ext (funext fun i => ih _ i.prop)
      (congrArg z.2 (reindex_cell _ _ _).symm))

end Szemeredi.Seeds.Grid
