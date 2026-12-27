module
public import Katznelson.Freeze

/-! In the simultaneous product, change the frozen coordinates starting at the last position. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function


variable {m : ℕ}

variable {A : Fin m → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem sync {C : Type} [Fintype C] {G : ∀ i, A i → A i → Prop}
    (h : ∀ i, High (G i) (Fintype.card C ^ Fintype.card (Later A i)))
    (f : (∀ i, A i) → C) :
    ∃ x : ∀ i, A i, ∃ y, (∀ i, G i (x i) (y i)) ∧ f x = f y := by
  classical
  have claim (n : ℕ) (hn : n ≤ m) :
      ∃ x : ∀ i, A i, ∀ i : Fin m, i.val < n →
        ∃ v, G i (x i) v ∧ ∀ y, After (i.val+1) x y → f y = f (update y i v) := by
    induction n with
    | zero =>
      exact ⟨fun i => Classical.choice (inferInstance : Nonempty (A i)),fun _ hi => by omega⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      let i : Fin m := ⟨n,hn⟩
      let g (v : A i) (z : Later A i) := f (splice (update x i v) i z)
      obtain ⟨a,b,hab,hg⟩ := (h i).any (C := Later A i → C) (by rw [Fintype.card_fun]) g
      refine ⟨update x i a, fun j hj => ?_⟩

      have hprev (y : ∀ i, A i) (hy : After (n+1) (update x i a) y) : After n x y := by
        intro k hk
        have hk' := hy k (by omega)
        rwa [update_of_ne (show k ≠ i by intro e; subst k; exact (lt_irrefl n) hk)] at hk'
      by_cases hji : j = i
      · subst j
        rw [update_self]
        refine ⟨b,hab,fun y hy => ?_⟩
        have hya := hy i (Nat.lt_succ_self n)
        rw [update_self] at hya
        have he := congrFun hg (fun j => y j.val)
        dsimp only [g] at he
        rw [splice_eq (hprev y hy) a,splice_eq (hprev y hy) b] at he
        have key : update y i a = y := by rw [hya,update_eq_self]
        rwa [key] at he
      · rw [update_of_ne hji]
        have hj' : j.val < n := by
          have : j.val ≠ n := fun he => hji (Fin.ext he)
          omega
        obtain ⟨v,hv,hy⟩ := hx j hj'
        exact ⟨v,hv,fun y h' => hy y (by
          intro k hk
          have he : k ≠ i := by intro h; subst k; change n < _ at hk; omega
          simpa only [update_of_ne he] using h' k hk)⟩

  obtain ⟨x,hx⟩ := claim m le_rfl
  choose y hy he using fun i => hx i i.isLt
  refine ⟨x,y,hy,?_⟩
  let mix (k : ℕ) (i : Fin m) := if i.val < k then x i else y i
  have step (k : ℕ) (hk : k < m) : f (mix (k+1)) = f (mix k) := by
    let i : Fin m := ⟨k,hk⟩
    have ha : After (i.val+1) x (mix (k+1)) := fun j hj => (ite_eq_left hj).symm
    rw [he i _ ha]
    congr 1
    funext j
    by_cases hh : j = i
    · subst j; simp [mix,i]
    rw [update_of_ne hh]
    have : j.val ≠ k := fun h => hh (Fin.ext h)
    simp [mix,show j.val < k+1 ↔ j.val < k by omega]
  have equal (k : ℕ) (hk : k ≤ m) : f (mix k) = f y := by
    induction k with
    | zero => simp [mix]
    | succ k ih => exact (step k hk).trans (ih (by omega))
  have hm : mix m = x := funext fun i => ite_eq_left i.isLt
  rw [← hm]
  exact equal m le_rfl

end Katznelson.DualGraph
end
