module
public import Szemeredi.ArrayGridLaw
public import Szemeredi.ArrayTensor

/-!
# Two countable index supplies

Even entries are the replicated distinguished locations. Odd entries
are auxiliary locations. A branch at y keeps the distinguished location
y in every direction and all auxiliary locations there.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)

variable {d : ℕ}

def reindex (f : Fin d → ℕ → ℕ) (u : Node d) : Node d := by
  refine ⟨fun i => (u.val i).map (f i),?_⟩
  obtain ⟨i,hi⟩ := u.prop
  exact ⟨i,by simp [hi]⟩

@[simp] theorem reindex_val (f : Fin d → ℕ → ℕ) (u : Node d) (i : Fin d) :
    (reindex f u).val i = (u.val i).map (f i) := rfl

theorem reindex_cell (f : Fin d → ℕ → ℕ) (s : Fin d → ℕ) (j : Face d) :
    reindex f (cell s j) = cell (fun i => f i (s i)) j := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases h : i ∈ j.val <;> simp [h]

theorem reindex_injective {f : Fin d → ℕ → ℕ} (h : ∀ i, Function.Injective (f i)) :
    Function.Injective (reindex f) := by
  intro u v he
  refine Subtype.ext (funext fun i => ?_)
  have ht : (u.val i).map (f i) = (v.val i).map (f i) := congrFun (congrArg Subtype.val he) i
  cases hu : u.val i <;> cases hv : v.val i <;> simp [hu,hv] at ht ⊢
  exact h i ht

def evenPerm (σ : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun n := if n % 2 = 0 then 2 * σ (n/2) else n
  invFun n := if n % 2 = 0 then 2 * σ.symm (n/2) else n
  left_inv n := by
    by_cases h : n % 2 = 0
    · simp [h]
      omega
    simp [h]
  right_inv n := by
    by_cases h : n % 2 = 0
    · simp [h]
      omega
    simp [h]

def evenAt (σ : Fin d → Equiv.Perm ℕ) (i : Fin d) := evenPerm (σ i)

def shell (x : ℕ) (n : ℕ) : ℕ := if n = 0 then 2 * x else 2 * n - 1

theorem shell_inj (x : ℕ) : Function.Injective (shell x) := by
  intro a b h
  unfold shell at h
  split at h <;> split at h <;> omega

theorem shell_perm (σ : Equiv.Perm ℕ) (x n : ℕ) : evenPerm σ (shell x n) = shell (σ x) n := by
  by_cases h : n = 0
  · simp [shell,h,evenPerm]
  have ho : (2*n-1) % 2 ≠ 0 := by omega
  simp [shell,h,evenPerm,ho]

def branch (s : Fin d → ℕ) := reindex (fun i => shell (s i))

theorem branch_inj (s : Fin d → ℕ) : Function.Injective (branch s) :=
  reindex_injective fun _ => shell_inj _

theorem branch_perm (σ : Fin d → Equiv.Perm ℕ) (s : Fin d → ℕ) (u : Node d) :
    rename (evenAt σ) (branch s u) = branch (fun i => σ i (s i)) u := by
  refine Subtype.ext (funext fun i => ?_)
  cases h : u.val i <;> simp [rename,evenAt,branch,h,shell_perm]

def active (u : Node d) : Node d := by
  refine ⟨fun i => (u.val i).bind (fun n => if n%2=0 then some (n/2) else none),?_⟩
  obtain ⟨i,hi⟩ := u.prop
  exact ⟨i,by simp [hi]⟩

theorem active_some (u : Node d) (i : Fin d) (n : ℕ) :
    (active u).val i = some n ↔ u.val i = some (2*n) := by
  cases h : u.val i with
  | none => simp [active,h]
  | some t =>
    by_cases he : t % 2 = 0 <;> simp [active,h,he] <;> omega

def zeroSupport (u : Node d) : Face d := by
  refine ⟨Finset.univ.filter (fun i => u.val i = some 0),?_⟩
  obtain ⟨i,hi⟩ := u.prop
  intro h
  have hh : i ∈ Finset.univ.filter (fun j => u.val j = some 0) :=
    h.symm ▸ Finset.mem_univ i
  have he := (Finset.mem_filter.mp hh).2
  simp [hi] at he

@[simp] theorem mem_zeroSupport (u : Node d) (i : Fin d) :
    i ∈ (zeroSupport u).val ↔ u.val i = some 0 := by simp [zeroSupport]

theorem active_branch (s : Fin d → ℕ) (u : Node d) :
    active (branch s u) = cell s (zeroSupport u) := by
  refine Subtype.ext (funext fun i => ?_)
  cases h : u.val i with
  | none => simp [active,branch,h]
  | some t =>
    by_cases ht : t = 0
    · simp [active,branch,h,ht,shell]
    have he : (2*t-1)%2 ≠ 0 := by omega
    simp [active,branch,h,ht,shell,he]

def collapse (u : Node d) := reindex (fun _ n => if n%2=0 then 0 else (n+1)/2) u

theorem branch_collapse (s : Fin d → ℕ) (u : Node d) (j : Face d)
    (h : active u ≤ cell s j) : branch s (collapse u) = u := by
  refine Subtype.ext (funext fun i => ?_)
  cases he : u.val i with
  | none => simp [branch,collapse,he]
  | some t =>
    by_cases ht : t%2=0
    · have hi := h i (t/2) ((active_some _ _ _).mpr (by rw [he]; congr 1; omega))
      simp only [cell_val] at hi
      split at hi
      · have h' := Option.some.inj hi
        simp [branch,collapse,he,ht,shell,h']
        omega
      contradiction
    have hn : (t+1)/2 ≠ 0 := by omega
    simp [branch,collapse,he,ht,shell,hn]
    omega

theorem active_le_iff (s : Fin d → ℕ) (u : Node d) (j : Face d) :
    active u ≤ cell s j ↔ ∃ v : Node d, zeroSupport v ≤ j ∧ branch s v = u := by
  constructor
  · intro h
    have he := branch_collapse s u j h
    refine ⟨collapse u,?_,he⟩
    have hi := support_mono (show active (branch s (collapse u)) ≤ cell s j by rw [he]; exact h)
    simpa [active_branch] using hi
  rintro ⟨v,hv,rfl⟩
  rw [active_branch]
  exact cell_mono _ hv

end Szemeredi.Seeds.Grid
