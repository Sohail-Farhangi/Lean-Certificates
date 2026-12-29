module
public import Covers.ElevenCover
public import Katznelson.CoverTest

/-! Both versions of the covering number in Question 29.2. Only the bounds are assertions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set Filter Topology Function MeasureTheory TopologicalSpace

def Permit (P : Set Profile) (C : Binary → Prop) : Prop :=
  ∃ R : Set ℕ, 0 ∉ R ∧ Necessary R P ∧ ∃ Y : Binary,
    Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary) ∧ C Y

def loose (P : Set Profile) (n : ℕ) := Permit P (fun Y => Y.act.Cover n Y.one)

def consecutive (P : Set Profile) (n : ℕ) :=
  Permit P (fun Y => ∀ x : Y.states, ∃ i : Fin n, Y.act i.val x ∈ Y.one)

variable {P : Set Profile} {n : ℕ}

theorem arbitrary (h : consecutive P n) : loose P n := by
  obtain ⟨R,h0,hR,Y,hY,e,h⟩ := h
  exact ⟨R,h0,hR,Y,hY,e,fun j => (j.val:ℤ),h⟩

theorem cons11 (hn : P.Nonempty) (hc : IsClosed P) : consecutive P 11 := by
  obtain ⟨R,h0,hR,Y,hY,h,e⟩ := Tempo.complete P hn hc
  exact ⟨R,h0,hR,Y,hY,e,h⟩

theorem needed_bohr (hp : P.Nontrivial) {R : Set ℕ} (hr : Necessary R P) : Bohr R := by
  apply Rotations.from_test
  apply Rotations.tr_one
  apply hr.test
  rintro A ⟨f⟩ g
  obtain ⟨x,hx,y,hy,hne⟩ := hp
  exact hne (congrArg Subtype.val (g.injective (f.injective
    (Subsingleton.elim (f (g ⟨x,hx⟩)) (f (g ⟨y,hy⟩))))))

theorem at_least_four (hp : P.Nontrivial) (hc : loose P n) : 4 ≤ n := by
  obtain ⟨R,_,hr,Y,hy,_,hv⟩ := hc
  by_contra! hn
  exact hy.2 ((Paper.three_cover Y.act (needed_bohr hp hr) (show n ≤ 3 by omega)).2 _ hv)

end Katznelson.Eleven
end
