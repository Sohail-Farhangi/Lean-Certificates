module
public import Revision.DGAtlas

/-! A word of elementary two-column shifts and row replacements. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
open Classical


variable {M s : ℕ} (H : Rows 2 M s)
abbrev Station := H.Board64

def Link (x y : H.Station) (a : Move 2) :=
  ∀ b, H.Live (x.p b) (y.p b) a

inductive Run : ℕ → H.Station → H.Station → ℤ → ℤ → Prop
  | refl (x) : Run 0 x x 0 0
  | more {l x y z e b a} : H.Link x y a → Run l y z e b →
      Run (l+1) x z (lead a 0 + e) (later a 0 + b)

variable {H} {x y z : H.Station} {l : ℕ} {e b : ℤ}

theorem Run.trans {j : ℕ} {u v : ℤ} (h : H.Run l x y e b) (k : H.Run j y z u v) :
    H.Run (l+j) x z (e+u) (b+v) := by
  induction h with
  | refl => simpa using k
  | @more l x y z e b a h _ ih =>
    rw [Nat.succ_add,add_assoc,add_assoc]
    exact .more h (ih k)

theorem Link.toRun {a : Move 2} (h : H.Link x y a) : H.Run 1 x y (lead a 0) (later a 0) := by
  simpa using Run.more h (.refl y)

variable (H)

def pushed (x : H.Station) (i : Fin 2) : H.Station where
  p := fun b => { x.p b with v := fun a => (x.p b).v a + H.push i }
  cover := x.cover

theorem push_link (x : H.Station) (i : Fin 2) : H.Link x (H.pushed x i) (some i) :=
  fun _ _ => ⟨rfl,rfl⟩

def splice (x y : H.Station) (D : Finset (Fin M)) : H.Station where
  p := fun b => {
    v := fun a i => if i ∈ D then (x.p b).v a i else (y.p b).v a i
    w := fun a i => if i ∈ D then (x.p b).w a i else (y.p b).w a i
    bounds := fun a i => by split <;> exact Frame.bounds _ _ _
    cover := fun i => by
      by_cases h : i ∈ D
      · simpa [h] using (x.p b).cover i
      · simpa [h] using (y.p b).cover i }
  cover := fun i => by
    by_cases h : i ∈ D
    · simpa [h] using x.cover i
    · simpa [h] using y.cover i

theorem spliced (x y : H.Station) (D : Finset (Fin M)) :
    H.Run D.card (H.splice x y D) y 0 0 := by
  induction D using Finset.induction_on with
  | empty =>
    have he : H.splice x y ∅ = y := by cases y; simp [splice]
    rw [he,card_empty]
    exact .refl _
  | @insert i D hi ih =>
    have h : H.Link (H.splice x y (insert i D)) (H.splice x y D) none := by
      intro b
      refine ⟨i,fun a j hj => ?_⟩
      cases a <;> simp [dummy,splice,hj,Coupled,grain] <;> positivity
    rw [card_insert_of_notMem hi]
    simpa [lead,later] using Run.more h ih

end Katznelson.FiniteRotation.Rows
end
