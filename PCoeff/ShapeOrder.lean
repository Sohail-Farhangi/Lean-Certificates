module

public import PCoeff.PrismSimple
public import PCoeff.PrismIncident

/-! # Order positions for vectors with zero entries -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Shape
variable {s c : ℝ} {V U : List (Fin k)} {v : Fin k → ℝ}


theorem span0 (A : List (Fin k)) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ spanLen A x := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact hx _

theorem pos0 (A : List (Fin k)) (hx : ∀ j, 0 ≤ x j) (i : Fin k) :
    0 ≤ position A x i := by
  induction A with
  | nil => exact le_rfl
  | cons j A ih =>
    rw [position]
    split
    · exact le_rfl
    exact add_nonneg (hx _) ih

theorem tip0 (hi : i ∈ A) (hx : ∀ j, 0 ≤ x j) :
    position A x i + x i ≤ spanLen A x := by
  obtain ⟨B,C,rfl,hi'⟩ := List.eq_append_cons_of_mem hi
  rw [position_at _ _ hi',spanLen_append]
  have hh := span0 C hx
  simp only [spanLen,List.map_cons,List.sum_cons] at hh ⊢
  linarith

theorem anchor (hn : A.Nodup) (hx : ∀ j, 0 ≤ x j) (hh : 0 < spanLen A x) :
    ∃ i ∈ A, 0 < x i ∧ position A x i + x i = spanLen A x := by
  induction A with
  | nil => simp [spanLen] at hh
  | cons i A ih =>
    have hs : spanLen (i::A) x = x i + spanLen A x := by simp [spanLen]
    rcases (span0 A hx).eq_or_lt with he|he
    · rw [hs,← he,add_zero] at hh ⊢
      exact ⟨i,List.mem_cons_self,hh,by simp [position]⟩
    obtain ⟨j,hj,hh',he'⟩ := ih (List.nodup_cons.mp hn).2 he
    refine ⟨j,List.mem_cons_of_mem _ hj,hh',?_⟩
    rw [hs,position,ite_eq_right (show j ≠ i from ?_),add_assoc,he']
    exact fun h ↦ (List.nodup_cons.mp hn).1 (h ▸ hj)

end Shape

end Prism
end PMix.Fixed
