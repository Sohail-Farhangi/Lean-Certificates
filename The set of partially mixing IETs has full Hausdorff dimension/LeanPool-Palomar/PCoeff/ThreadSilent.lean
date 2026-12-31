module

public import PCoeff.ThreadMeet

/-! # Passing any string of empty losing labels -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


theorem Pair.skip (hc : Pair p C) (hp : p.Valid) (h : Walk p l q)
    (hz : ∀ e ∈ l, C e.loser = []) : Pair q C := by
  induction h with
  | nil => exact hc
  | cons he _ ih =>
    exact ih (hc.silent he hp (hz _ List.mem_cons_self)) (he.valid hp)
      (fun e he ↦ hz e (List.mem_cons_of_mem _ he))

theorem Pair.advance (hc : Pair p C) (hp : p.Valid)
    (h : p = orient σ (A ++ [i]) V) (hw : C i ≠ []) (hi : i ≠ j)
    (hl : Tail V C j) : ∃ q, Reach p q ∧ Pair q C ∧ Ends q i j := by
  have hn : V.Nodup ∧ i ∈ V := by
    subst p
    cases σ with
    | top => exact ⟨hp.2.1,(hp.2.2 i).2⟩
    | bottom => exact ⟨hp.1,(hp.2.2 i).1⟩
  obtain ⟨B,E,rfl,hE⟩ := hl
  have hb : i ∈ B := by
    rcases List.mem_append.mp hn.2 with g|g
    · exact g
    exact False.elim (hw (hE i ((List.mem_cons.mp g).resolve_left hi)))
  obtain ⟨D,F,rfl,hD⟩ := List.eq_append_cons_of_mem hb
  have hn' := hn.1
  rw [List.append_assoc,List.cons_append] at hn' h
  have hf := (List.nodup_cons.mp (List.nodup_append.mp hn').2.1).1
  rw [List.mem_append,not_or] at hf
  have hl := walk_run σ i A D (F++[j]) E.reverse
    hD
    (by simp [hf.1,hi]) (by rw [List.mem_reverse]; exact fun hi' ↦ hw (hE i hi'))
  rw [List.reverse_reverse, List.append_assoc F,show [j] ++ E = j::E by rfl,← h] at hl
  refine ⟨_,⟨_,hl⟩,hc.skip hp hl ?_,σ,A,D++i::(E++F),by simp⟩
  intro e he
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
  exact hE _ (List.mem_reverse.mp ho)

end Thread

end Hinge

end Prism
end PMix.Fixed
