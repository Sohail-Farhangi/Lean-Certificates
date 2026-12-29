module

public import RankOne.Space
public import Mathlib.Data.ZMod.Basic

/-!
# A finite symbolic model

Repeat the top tower periodically. Starting at the top and descending
one stage at a time, mark each base at its prescribed offsets. All the
copies remain separated. Changing the initial residue translates the
entire configuration.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Recipe
variable (R : Recipe)

instance hne (t : ℕ) : NeZero (R.h t) := ⟨(R.hpos t).ne'⟩

/-- Work downwards in one word of length h t, repeated periodically.
Only columns s ≤ t are used. -/
def starts (t : ℕ) (s : ℕ) : Set (ZMod (R.h t)) :=
  if hs : s < t then {u | ∃ j, u - (R.base s j:ZMod (R.h t)) ∈ starts t (s+1)}
  else {0}
termination_by t-s

lemma starts_top (t : ℕ) : R.starts t t = {0} := by
  rw [starts,dite_eq_right (lt_irrefl _)]

lemma starts_prev {s t : ℕ} (hs : s < t) (u : ZMod (R.h t)) :
    u ∈ R.starts t s ↔ ∃ j, u - (R.base s j:ZMod (R.h t)) ∈ R.starts t (s+1) := by
  rw [starts,dite_eq_left hs]
  rfl

lemma starts_unique {s t : ℕ} (hs : s ≤ t) (u : ZMod (R.h t)) :
    ∀ i j : ℕ, i < R.h s → j < R.h s →
      u - i ∈ R.starts t s → u - j ∈ R.starts t s → i = j := by
  induction hs using Nat.decreasingInduction with
  | self =>
    intro i j hi hj pi pj
    rw [starts_top,mem_singleton_iff,sub_eq_zero] at pi pj
    simpa only [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] using
      congrArg ZMod.val (pi.symm.trans pj)
  | of_succ s hs ih =>
    intro i j hi hj pi pj
    obtain ⟨a,ha⟩ := (R.starts_prev hs _).mp pi
    obtain ⟨b,hb⟩ := (R.starts_prev hs _).mp pj
    rw [sub_sub,← Nat.cast_add] at ha hb
    have e := ih _ _ (by have := R.pad s a; omega) (by have := R.pad s b; omega) ha hb
    by_cases hab : a = b
    · subst b; omega
    · rcases R.sep s a b hab with h|h <;> omega

open Classical in
def word (t : ℕ) (u : ZMod (R.h t)) : X :=
  fun i s ↦ if u + (i:ZMod (R.h t)) ∈ R.starts t s then true else false

lemma shift_word (t : ℕ) (u : ZMod (R.h t)) (k : ℤ) :
    shift k (R.word t u) = R.word t (u+k) := by
  ext i s
  simp [shift,word,add_comm,add_assoc]

lemma mark_word (t s : ℕ) (u : ZMod (R.h t)) (i : ℕ) :
    R.word t u ∈ mark s i ↔ u - i ∈ R.starts t s := by
  simp [word,mark,sub_eq_add_neg]

lemma separated_word {s t : ℕ} (hs : s ≤ t) (u : ZMod (R.h t)) :
    R.word t u ∈ R.separated s := by
  intro i j hi hj
  exact Fin.ext (R.starts_unique hs u i j i.isLt j.isLt
    ((R.mark_word ..).mp hi) ((R.mark_word ..).mp hj))

lemma copied_word {s t : ℕ} (hs : s < t) (u : ZMod (R.h t)) :
    R.word t u ∈ R.copied s := by
  change R.word t u ∈ mark s ((0:ℕ):ℤ) ↔ _
  rw [R.mark_word,Nat.cast_zero,sub_zero,R.starts_prev hs]
  exact exists_congr fun j ↦ (R.mark_word ..).symm

lemma full_word (t : ℕ) (u : ZMod (R.h t)) :
    ∃ i : Fin (R.h t), R.word t u ∈ mark t i.val := by
  refine ⟨⟨u.val,u.val_lt⟩,?_⟩
  rw [R.mark_word,R.starts_top]
  simp

end Recipe
end RankOne
