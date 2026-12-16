module
public import Katznelson.Relations

/-! A triangular product rule for finite directed graphs.
The target for an early coordinate may be chosen before any of the
later coordinates are known. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Function
variable {m : ℕ}

def High {A : Type} (G : A → A → Prop) (K : ℕ) : Prop :=
  ∀ c : A → Fin K, ∃ x y, G x y ∧ c x = c y

theorem High.any {A : Type} {G : A → A → Prop} {K : ℕ} (h : High G K)
    {C : Type} [Fintype C] (hcard : Fintype.card C ≤ K) (f : A → C) :
    ∃ x y, G x y ∧ f x = f y := by
  let e := Fintype.equivFin C
  obtain ⟨x,y,he,hf⟩ := h (fun x => Fin.castLE hcard (e (f x)))
  exact ⟨x,y,he,e.injective (Fin.castLE_injective hcard hf)⟩

abbrev Later (A : Fin m → Type) (i : Fin m) := (j : {j : Fin m // i < j}) → A j.val

variable {A : Fin m → Type}
def splice (x : ∀ i, A i) (i : Fin m) (z : Later A i) : ∀ j, A j :=
  fun j => if h : i < j then z ⟨j,h⟩ else x j

def After (j : ℕ) (x y : ∀ i, A i) := ∀ i : Fin m, i.val < j → x i = y i

theorem splice_eq {x y : ∀ i, A i} {i : Fin m}
    (h : After i.val x y) (v : A i) :
    splice (update x i v) i (fun j => y j.val) = update y i v := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [splice]
  rw [splice, update_of_ne hji, update_of_ne hji]
  split
  · rfl
  · apply h
    omega

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem freeze {C : Type} [Fintype C] {G : ∀ i, A i → A i → Prop}
    (h : ∀ i, High (G i) (Fintype.card C ^ Fintype.card (Later A i)))
    (f : (∀ i, A i) → C) :
    ∃ x : ∀ i, A i, ∀ i, ∃ v, G i (x i) v ∧ f x = f (update x i v) := by
  classical
  have claim (n : ℕ) (hn : n ≤ m) :
      ∃ x : ∀ i, A i, ∀ i : Fin m, i.val < n →
        ∃ v, G i (x i) v ∧ ∀ y, After n x y → f y = f (update y i v) := by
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
        exact ⟨v,hv,fun y h' => hy y (hprev y h')⟩
  obtain ⟨x,hx⟩ := claim m le_rfl
  refine ⟨x,fun i => ?_⟩
  obtain ⟨v,hv,he⟩ := hx i i.isLt
  exact ⟨v,hv,he x (fun _ _ => rfl)⟩

end Katznelson
end
