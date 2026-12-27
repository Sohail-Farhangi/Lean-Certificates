module
public import Katznelson.Freeze

/-! A shift graph replaces spectral estimates in the axis clock. A new vertex is an oriented edge of the previous graph. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function


variable {V : Type} (E : V → V → Prop)

abbrev Arc := {p : V × V // E p.1 p.2}

def follows (p q : Arc E) : Prop := p.val.2 = q.val.1

theorem raise {q : ℕ} (h : High E (2^q)) : High (follows E) q := by
  classical
  intro c
  let S (x : V) (j : Fin q) : Bool := decide (∃ a : Arc E, a.val.1 = x ∧ c a = j)
  obtain ⟨x,y,he,hs⟩ := h.any (by simp) S
  let a : Arc E := ⟨(x,y),he⟩
  have hu : S y (c a) := by
    rw [← hs]
    exact decide_eq_true (show ∃ b : Arc E, b.val.1 = x ∧ c b = c a from ⟨_,rfl,rfl⟩)
  obtain ⟨b,hb,hc⟩ := of_decide_eq_true hu
  exact ⟨a,b,hb.symm,hc.symm⟩

structure Clock (q n : ℕ) where
  V : Type
  fin : Fintype V
  r : ℕ
  E : V → V → Prop
  high : High E q
  last : V → Fin r
  up : ∀ x y, E x y → last x < last y
  tick : V → Fin r → ℕ
  zero : ∀ x i, last x < i → tick x i = 0
  main : ∀ x, tick x (last x) = n
  side : ∀ x y, E x y → ∀ i, i ≠ last y →
    tick y i ≤ tick x i ∧ tick x i ≤ tick y i + 1

attribute [instance] Clock.fin

theorem clock (n q : ℕ) : Nonempty (Clock q n) := by
  classical
  induction n generalizing q with
  | zero =>
    refine ⟨⟨Fin (q+1),inferInstance,q+1,(· < ·),?_,id,fun _ _ h => h,fun _ _ => 0,
      fun _ _ _ => rfl,fun _ => rfl,fun _ _ _ _ _ => ⟨le_rfl,Nat.le_succ 0⟩⟩⟩
    intro c
    obtain ⟨x,y,hxy,h⟩ := Fintype.exists_ne_map_eq_of_card_lt c
      (by simp [Fintype.card_fin])
    rcases lt_or_gt_of_ne hxy with h'|h'
    · exact ⟨x,y,h',h⟩
    exact ⟨y,x,h',h.symm⟩
  | succ n ih =>
    obtain ⟨A⟩ := ih (2^q)
    let b (p : Arc A.E) := A.last p.val.2
    let tick (p : Arc A.E) (i : Fin A.r) := if i = b p then n+1 else A.tick p.val.1 i
    have less (p : Arc A.E) : A.last p.val.1 < b p := A.up _ _ p.property
    have rise (p s : Arc A.E) (h : follows A.E p s) : b p < b s := by
      change p.val.2 = s.val.1 at h
      exact (congrArg A.last h).trans_lt (less s)
    refine ⟨⟨Arc A.E,inferInstance,A.r,follows A.E,raise A.E A.high,b,rise,tick,
      fun p i hi => ?_,fun p => by simp [tick],fun p s h i hi => ?_⟩⟩
    · rw [show tick p i = _ from ite_eq_right hi.ne']
      exact A.zero _ _ ((less p).trans hi)
    simp only [tick,ite_eq_right hi]
    change p.val.2 = s.val.1 at h
    rw [← h]
    by_cases h' : i = b p
    · rw [ite_eq_left h',h']
      change A.tick p.val.2 (A.last p.val.2) ≤ _ ∧ _
      rw [A.main]
      omega
    rw [ite_eq_right h']
    exact A.side _ _ p.property _ h'

end Katznelson.DualGraph
end
