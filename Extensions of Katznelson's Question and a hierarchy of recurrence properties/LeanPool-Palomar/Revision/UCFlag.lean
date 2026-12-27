module
public import Revision.UCPiv

/-! Intersection with the identity congruences forces membership of the identity, one weight at a time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Congruences
variable {A : Register} {P : Auto A → Prop}

open scoped Classical
def cell (A : Register) (i j : A.I) : A.Row :=
  fun a b => if i = a ∧ j = b then 1 else 0

theorem cells (A : Register) (r : A.Row) :
    r = ∑ i, ∑ j, r i j • cell A i j := by
  ext a b
  simp [Finset.sum_apply,cell,ite_and]

theorem low_cell {k : ℕ} {i : A.I} (hi : A.wt i < k) (j : A.I) :
    A.Below k (cell A i j) := by
  intro a b ha
  have hn : i ≠ a := fun e => hi.not_ge (e.symm ▸ ha)
  simp [cell,hn]

theorem cell_test {k : ℕ} (f : Auto A)
    (h : ∀ i j, A.wt i < k → f (cell A i j) = cell A i j) : Fixed f k := by
  intro r hr
  have eq : f (∑ i, ∑ j, r i j • cell A i j) = ∑ i, ∑ j, r i j • cell A i j := by
    simp only [map_sum,map_zsmul]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases hi : A.wt i < k
    · rw [h _ _ hi]
    simp [hr _ _ (not_lt.mp hi)]
  rwa [← cells] at eq

theorem flags (hp : Torsor P) (ha : Approx P) (ht : ∀ f, P f → Tri f)
    (k : ℕ) : Approx (fun f => P f ∧ Fixed f k) := by
  induction k with
  | zero =>
    intro n hn
    obtain ⟨f,hf,he⟩ := ha n hn
    refine ⟨f,⟨hf,fun r hr => ?_⟩,he⟩
    have he' : r = 0 := funext fun i => funext fun j => hr i j (Nat.zero_le _)
    rw [he',map_zero]
  | succ k ih =>
    let J := {i : A.I // A.wt i < k+1} × A.I × A.I × A.I
    let r : J → A.Row := fun x => cell A x.1.val x.2.1
    let u := fun (x : J) (f : Auto A) => δ f (r x) x.2.2.1 x.2.2.2
    have hm := impose (combine hp (fixed_torsor A k)) ih u
      (fun x f g h pf pg ph => by
        unfold u
        rw [increment (ht _ pf.1) (ht _ pg.1) pg.2 ph.2 (low_cell x.1.property x.2.1)]
        rfl)
      (fun x _ _ _ hs => hs.coord (r x) x.2.2.1 x.2.2.2) Finset.univ
    intro n hn
    obtain ⟨f,⟨⟨hf,_⟩,hu⟩,he⟩ := hm n hn
    refine ⟨f,⟨hf,cell_test f ?_⟩,he⟩
    intro i j hi
    ext a b
    exact sub_eq_zero.mp (hu (⟨i,hi⟩,j,a,b) (Finset.mem_univ _))

theorem identity (hp : Torsor P) (ha : Approx P) (ht : ∀ f, P f → Tri f) :
    P (AddEquiv.refl A.Row) := by
  obtain ⟨f,⟨hf,he⟩,_⟩ := flags hp ha ht (Finset.univ.sup A.wt+1) 1 (by decide)
  have he' : f = AddEquiv.refl A.Row := AddEquiv.ext fun r => he r
    (fun i _ hi => False.elim ((Nat.not_succ_le_self _)
      (hi.trans (Finset.le_sup (f:=A.wt) (Finset.mem_univ i)))))
  rwa [← he']


end Congruences

end RegisterAction

end Katznelson.Lifting
end
