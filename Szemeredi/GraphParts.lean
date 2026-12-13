module
public import Szemeredi.GraphResidual

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Indexing the two layers after adjoining a part -/

namespace Parts

abbrev SetOf (d : ℕ) := Finset (Fin d)
variable {d : ℕ}

def tail (j : Face (d+1)) : SetOf d :=
  Finset.univ.filter (fun r : Fin d => r.succ ∈ j.val)

def star (j : Face (d+1)) := 0 ∈ j.val
instance (j : Face (d+1)) : Decidable (star j) := inferInstanceAs (Decidable (0 ∈ j.val))

@[simp] theorem mem_tail (j : Face (d+1)) (r : Fin d) :
    r ∈ tail j ↔ r.succ ∈ j.val := by simp [tail]

theorem le_iff (i j : Face (d+1)) : i ≤ j ↔ tail i ≤ tail j ∧ (star i → star j) := by
  constructor
  · exact fun h => ⟨fun r hr => (mem_tail j r).mpr (h ((mem_tail i r).mp hr)),fun h' => h h'⟩
  · rintro ⟨h,h'⟩
    intro r
    induction r using Fin.cases with
    | zero => exact h'
    | succ r => exact fun hr => (mem_tail j r).mp (h ((mem_tail i r).mpr hr))

def bare (s : SetOf d) : Face (d+1) :=
  ⟨s.image Fin.succ,fun he => by have h := Finset.eq_univ_iff_forall.mp he 0; simp at h⟩

@[simp] theorem bare_tail (s : SetOf d) : tail (bare s) = s := by
  ext i
  simp [bare]

@[simp] theorem bare_plain (s : SetOf d) : ¬ star (bare s) := by simp [bare,star]

theorem proper {j : Face (d+1)} (h : star j) : tail j ≠ Finset.univ := by
  intro e
  apply j.property
  apply Finset.eq_univ_of_forall
  intro r
  induction r using Fin.cases with
  | zero => exact h
  | succ r => exact (mem_tail j r).mp (e.symm ▸ Finset.mem_univ r)

def full (s : Face d) : Face (d+1) := by
  refine ⟨insert 0 (s.val.image Fin.succ),?_⟩
  intro h
  exact s.property (Finset.eq_univ_of_forall fun r => by
    have h' := Finset.eq_univ_iff_forall.mp h r.succ
    simpa using h')

@[simp] theorem full_tail (s : Face d) : tail (full s) = s.val := by
  ext i
  simp [full]

@[simp] theorem full_star (s : Face d) : star (full s) := by simp [star,full]

theorem bare_lt {s : SetOf d} {j : Face (d+1)} (h : s < tail j) : bare s < j := by
  rw [lt_iff_le_not_ge,le_iff,le_iff]
  simp [h.le,h.not_ge]

theorem bare_lt_star {j : Face (d+1)} (h : star j) : bare (tail j) < j := by
  rw [lt_iff_le_not_ge,le_iff,le_iff]
  simp [h]

theorem full_lt {s : SetOf d} {j : Face (d+1)} (h : s < tail j) (hj : star j) :
    full ⟨s, (ne_top_of_lt h)⟩ < j := by
  rw [lt_iff_le_not_ge,le_iff,le_iff]
  simp [hj,h.le,h.not_ge]

theorem opposite_zero : opposite (0 : Fin (d+1)) = bare Finset.univ := by
  apply Subtype.ext
  ext i
  induction i using Fin.cases <;> simp [opposite,bare]

theorem opposite_succ (r : Fin d) : opposite r.succ = full (opposite r) := by
  apply Subtype.ext
  ext i
  induction i using Fin.cases <;> simp [opposite,full,Ne.symm (Fin.succ_ne_zero r)]

end Parts
end Szemeredi.Graph
