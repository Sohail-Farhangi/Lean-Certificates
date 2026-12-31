module

public import PCoeff.EdgeSandwich

/-! # Finitely many words in the prescribed absolute class -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


theorem bounded_words (k N : ℕ) :
    {w : List (Fin k) | w.length ≤ N}.Finite := by
  induction N with
  | zero =>
    simp
  | succ n ih =>
    refine ((Set.finite_univ (α := Fin k) |>.prod ih).image
      (fun q ↦ q.1 :: q.2) |>.insert []).subset ?_
    rintro (_|⟨i,w⟩) hw
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨(i,w),⟨Set.mem_univ _,Nat.le_of_succ_le_succ hw⟩,rfl⟩

theorem time_ge (l : List (Arrow (Fin k))) (w : List (Fin k)) :
    w.length ≤ time l w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.length_cons,time,List.map_cons,List.sum_cons]
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add (itinerary_pos _ _) ih)

def eligible (p : Rows (Fin k)) (v : Fin k → ℝ) :=
  {w : List (Fin k) | w ≠ [] ∧ height p (vector w - v) = 0}

theorem finite_eligible (hr : Standard r) (v : Fin k → ℝ) :
    (eligible r v).Finite := by
  obtain ⟨p,hp,ha,_,⟨l,hl⟩,_⟩ := get_absolute hr
  obtain ⟨N,hN⟩ := exists_nat_gt (tick l ⬝ᵥ v)
  refine (bounded_words k N).subset fun w hw ↦ ?_
  have h := ha.kills hl hp hw.2
  rw [dotProduct_sub,← time_eq,sub_eq_zero] at h
  have h' : (time l w : ℝ) < N := h ▸ hN
  exact (time_ge l w).trans (le_of_lt (by exact_mod_cast h'))

end Edge

end PMix.Fixed
