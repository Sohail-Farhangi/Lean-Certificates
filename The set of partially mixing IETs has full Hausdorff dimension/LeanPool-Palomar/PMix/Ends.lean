module

public import PMix.Rauzy
public import Mathlib.Data.List.Nodup

/-!
# Ends of labelled rows and reversible paths

The two terminal labels determine both possible moves. In particular if
a member of a distinguished subset is playing, then it or another member
of that subset still plays at the next step unless it loses to an outsider.
-/
@[expose] public section
namespace PMix.Rauzy

variable {α : Type*} {p q r : Rows α} {a b : α} {e f : Arrow α}

def Ends (p : Rows α) (a b : α) : Prop :=
  ∃ (s : Side) (A B : List α), p = orient s (A ++ [a]) (B ++ [b])

theorem Ends.swap (h : Ends p a b) : Ends p b a := by
  obtain ⟨s,A,B,rfl⟩ := h
  cases s
  · exact ⟨.bottom,B,A,rfl⟩
  · exact ⟨.top,B,A,rfl⟩

theorem last_eq {A B : List α} (h : A ++ [a] = B ++ [b]) : a = b :=
  (List.cons.inj (List.append_inj' h rfl).2).1

theorem Ends.eq_or_swap {c d : α} (h : Ends p a b) (h' : Ends p c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨s,A,B,rfl⟩ := h
  obtain ⟨t,C,D,he⟩ := h'
  cases s <;> cases t <;> simp only [orient,Rows.mk.injEq] at he
  · exact Or.inl ⟨last_eq he.1,last_eq he.2⟩
  · exact Or.inr ⟨last_eq he.1,last_eq he.2⟩
  · exact Or.inr ⟨last_eq he.2,last_eq he.1⟩
  · exact Or.inl ⟨last_eq he.2,last_eq he.1⟩

theorem Step.ends (h : Step p e q) : Ends p e.winner e.loser := by
  obtain ⟨_,A,B,C,_,_,rfl,_⟩ := h
  refine ⟨e.side,A,B ++ e.winner :: C,?_⟩
  simp [List.append_assoc]

theorem Step.carries (h : Step p e q) :
    ∃ b, e.winner ≠ b ∧ Ends q e.winner b := by
  obtain ⟨hne,A,B,C,_,hw,_,rfl⟩ := h
  cases C using List.reverseRecOn with
  | nil => exact ⟨e.loser,hne,e.side,A,B ++ [e.winner],by simp⟩
  | append_singleton l x =>
    simp only [List.mem_append,List.mem_singleton,not_or] at hw
    exact ⟨x,hw.2,e.side,A,B ++ e.winner :: e.loser :: l,by simp⟩

theorem Ends.move (h : Ends p a b) (hp : p.Valid) (hne : a ≠ b) :
    ∃ e q, Step p e q ∧ e.winner = a ∧ e.loser = b := by
  obtain ⟨s,A,B,rfl⟩ := h
  have hb : (B ++ [b]).Nodup ∧ a ∈ B ++ [b] := by
    cases s
    · exact ⟨hp.2.1, (hp.2.2 a).2⟩
    · exact ⟨hp.1, (hp.2.2 a).1⟩
  have hB : a ∈ B := by simpa [hne] using hb.2
  obtain ⟨D,C,rfl⟩ := List.append_of_mem hB
  have hh := List.nodup_append'.mp (List.nodup_append'.mp hb.1).1
  refine ⟨⟨s,a,b⟩,_,⟨hne,A,D,C,?_,?_,?_,rfl⟩,rfl,rfl⟩
  · exact fun ha ↦ hh.2.2 ha List.mem_cons_self
  · exact (List.nodup_cons.mp hh.2.1).1
  · simp [List.append_assoc]

theorem Step.reverse (h : Step p e q) : ∃ l, Walk q l p := by
  obtain ⟨hne,A,B,C,hb,hc,rfl,rfl⟩ := h
  refine ⟨arrows e.side e.winner C.reverse,?_⟩
  simpa using walk_run e.side e.winner A B [e.loser] C.reverse hb
    (by simpa using hne) (by simpa using hc)

theorem Walk.reverse {l : List (Arrow α)} (h : Walk p l q) : ∃ k, Walk q k p := by
  induction h with
  | nil => exact ⟨_,.nil _⟩
  | cons he _ ih =>
    obtain ⟨_,hr⟩ := he.reverse
    obtain ⟨_,ht⟩ := ih
    exact ⟨_,ht.append hr⟩

theorem Walk.ends {l : List (Arrow α)} (h : Walk p l q)
    (hp : ∃ a b, a ≠ b ∧ Ends p a b) : ∃ a b, a ≠ b ∧ Ends q a b := by
  induction h with
  | nil => exact hp
  | cons he _ ih => exact ih ⟨_,he.carries⟩

end PMix.Rauzy
