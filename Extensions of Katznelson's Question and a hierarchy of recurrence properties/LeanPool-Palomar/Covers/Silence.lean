module
public import Covers.Diff

/-! Disjoint support of the two finite changes used in a comparison. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

abbrev stroke (s : Jump P A) := (tape P A).move s

theorem off_range (s : Jump P A) {t : ℕ} (h : t < s.i ∨ s.l < t) : stroke s t = 0 := by
  have hl := s.before
  have hn : t ≠ s.l := by omega
  have hi : t ≠ s.i := by omega
  have ht : ¬takes P s.n s.i t := fun hh => by
    have hu := (takes_iff s t).mp hh
    have h1 : s.i ≤ t := hu.1.1
    have h2 : t < s.l := hu.1.2
    omega
  funext j
  by_cases e : j = 1
  · subst j; exact (tape_addr s t).trans (diff_quiet _ hn ht)
  cases hu : s.bit <;> simp [stroke,Program.move,tape,sign,hu,lone,e,hi]

theorem stroke_bound (s : Jump P A) : FiniteAt (s.l+1) (stroke s) :=
  fun _ h => off_range s (Or.inr h)

theorem quiet_pair (a d : Jump P A) (t : ℕ) : quiet ((stroke a + stroke d) t) := by
  intro j hj
  rw [Pi.add_apply,Pi.add_apply,stroke,stroke,tape_quiet _ _ j hj,tape_quiet _ _ j hj,add_zero]

theorem sum_bound {a d : Jump P A} (h : a.Next d) : FiniteAt (d.l+1) (stroke a + stroke d) := by
  intro t ht
  have hl := h.2.2.1.trans d.before
  rw [Pi.add_apply,stroke_bound a _ (by omega),stroke_bound d _ ht,zero_add]

end Katznelson.Eleven
end
