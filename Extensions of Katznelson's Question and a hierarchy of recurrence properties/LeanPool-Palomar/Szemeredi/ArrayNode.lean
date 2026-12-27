module
public import Szemeredi.ArrayShape
public import Szemeredi.GraphHierarchy

/-! # Geometry of nodes in a replicated grid -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Grid

open Graph (Face)

variable {d : ℕ}

instance (priority := high) nodeOrder : PartialOrder (Node d) where
  le := below
  le_refl := below_refl
  le_trans _ _ _ := below_trans
  le_antisymm u v h k := by
    refine Subtype.ext (funext fun i => ?_)
    cases h₁ : u.val i with
    | some n => exact (h i n h₁).symm
    | none =>
      cases h₂ : v.val i with
      | none => rfl
      | some n => exact h₁.symm.trans (k i n h₂)

instance (priority := high) : LE (Node d) := nodeOrder.toLE
instance (priority := high) : LT (Node d) := nodeOrder.toLT

def cell (x : Fin d → ℕ) (i : Face d) : Node d := by
  refine ⟨fun j => if j ∈ i.val then some (x j) else none,?_⟩
  obtain ⟨j,_,hj⟩ := Finset.not_subset.mp
    (show ¬ Finset.univ ⊆ i.val from fun h => i.prop (le_antisymm (Finset.subset_univ _) h))
  exact ⟨j,by simp [hj]⟩

def support (u : Node d) : Face d := by
  refine ⟨Finset.univ.filter (fun i => u.val i ≠ none),?_⟩
  obtain ⟨j,hj⟩ := u.prop
  intro h
  have hh : j ∈ Finset.univ.filter (fun i => u.val i ≠ none) := h.symm ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hh).2 hj

def address (u : Node d) : Fin d → ℕ := fun i => (u.val i).getD 0

def rename (σ : Fin d → Equiv.Perm ℕ) (u : Node d) : Node d := by
  refine ⟨fun i => (u.val i).map (σ i),?_⟩
  obtain ⟨i,hi⟩ := u.prop
  exact ⟨i,by simp [hi]⟩

def origin (u : Node d) : Prop := ∀ i n, u.val i = some n → n = 0

@[simp] theorem mem_support (u : Node d) (i : Fin d) :
    i ∈ (support u).val ↔ u.val i ≠ none := by simp [support]

@[simp] theorem cell_val (x : Fin d → ℕ) (i : Face d) (j : Fin d) :
    (cell x i).val j = if j ∈ i.val then some (x j) else none := rfl

@[simp] theorem support_cell (x : Fin d → ℕ) (i : Face d) : support (cell x i) = i := by
  refine Subtype.ext (Finset.ext fun j => ?_)
  by_cases h : j ∈ i.val <;> simp [h]

theorem cell_eq (x y : Fin d → ℕ) (i : Face d) (he : ∀ j ∈ i.val, x j = y j) :
    cell x i = cell y i := by
  refine Subtype.ext (funext fun j => ?_)
  by_cases h : j ∈ i.val <;> simp [h,he]

@[simp] theorem cell_address (u : Node d) : cell (address u) (support u) = u := by
  refine Subtype.ext (funext fun j => ?_)
  cases h : u.val j <;> simp [h,address]

theorem support_mono : Monotone (support (d := d)) := by
  intro u v huv i hi
  obtain ⟨n,hn⟩ := Option.ne_none_iff_exists'.mp ((mem_support _ _).mp hi)
  exact (mem_support _ _).mpr (by rw [huv i n hn]; simp)

theorem cell_mono (x : Fin d → ℕ) : Monotone (cell x) := by
  intro i j hij k n hn
  by_cases h : k ∈ i.val
  · simpa [hij h] using (show some (x k) = some n by simpa [h] using hn)
  simp [h] at hn

theorem cell_of_le {u : Node d} {x : Fin d → ℕ} {i : Face d}
    (h : u ≤ cell x i) : cell x (support u) = u := by
  refine Subtype.ext (funext fun j => ?_)
  cases he : u.val j with
  | none => simp [he]
  | some n =>
    have hu := h j n he
    simp only [cell_val] at hu
    split at hu
    · simp [he,hu]
    · contradiction

theorem same_of_le {u v : Node d} (h : u ≤ v) (hs : support u = support v) : u = v := by
  have he := cell_of_le (x := address v) (i := support v) (u := u) (by rwa [cell_address])
  rwa [hs,cell_address,eq_comm] at he

theorem cell_lt {x : Fin d → ℕ} {i j : Face d} (h : i < j) : cell x i < cell x j := by
  refine (cell_mono x h.le).lt_of_ne ?_
  intro he
  exact h.ne (by simpa using congrArg support he)

theorem support_strict : StrictMono (support (d := d)) :=
  fun _ _ h => (support_mono h.le).lt_of_ne fun hs => h.ne (same_of_le h.le hs)

instance (u : Node d) : Finite (Iic u) := by
  apply Finite.of_injective (fun v : Iic u => support v.val)
  intro v w h
  have hv := cell_of_le (x := address u) (i := support u) (u := v.val) (by
    rw [cell_address]; exact v.prop)
  have hw := cell_of_le (x := address u) (i := support u) (u := w.val) (by
    rw [cell_address]; exact w.prop)
  exact Subtype.ext (hv.symm.trans ((congrArg _ h).trans hw))

end Szemeredi.Seeds.Grid
